"""Scores a world model. Controllers see images and forces only; the true state drives the simulator, the probes and the scores."""
import math, sys, time, numpy as np, torch
from pend import sample, render, step, DT
from train import load, device
NEAR = math.radians(8.6)
QUICK = 1  # raised by the self-test in run.py to shrink every check
wrap = lambda a: (a + math.pi) % (2 * math.pi) - math.pi
feat = lambda s: torch.stack([s[..., 0], s[..., 1].sin(), s[..., 1].cos(), s[..., 2].sin(), s[..., 2].cos(), *s[..., 3:].unbind(-1)], -1)
state = lambda y: torch.stack([y[..., 0], torch.atan2(y[..., 1], y[..., 2]), torch.atan2(y[..., 3], y[..., 4]), *y[..., 5:].unbind(-1)], -1)


@torch.no_grad()
def data(m, B, near, dev, T=12):
    S, A, Z = [], [], []
    while sum(map(len, S)) < B / QUICK: s, a = sample(256, T, near, dev); S.append(s); A.append(a); Z.append(m.encode(render(s)))
    return torch.cat(S), torch.cat(A), torch.cat(Z)


def probe(m, near, dev, steps=5000):
    S, _, Z = data(m, 12000, near, dev); Y = feat(S[:, 2:]).reshape(-1, 8); Z = Z.reshape(-1, m.d); mu, sd = Y.mean(0), Y.std(0) + 1e-6
    zm, zs = Z.mean(0), Z.std(0) + 1e-6; a = torch.nn.SiLU; steps = steps // QUICK
    p = torch.nn.Sequential(torch.nn.Linear(m.d, 256), a(), torch.nn.Linear(256, 256), a(), torch.nn.Linear(256, 8)).to(dev)
    o = torch.optim.Adam(p.parameters(), 2e-3)
    for n in range(steps):
        for g in o.param_groups: g['lr'] = 2e-3 * (.5 + .5 * math.cos(math.pi * n / steps))
        i = torch.randint(len(Z), (1024,), device=dev); l = ((p((Z[i] - zm) / zs) - (Y[i] - mu) / sd) ** 2).mean(); o.zero_grad(); l.backward(); o.step()
    return lambda z: p((z - zm) / zs).detach() * sd + mu


def riccati(A, B, Q, R, n=150):
    S = Q
    for _ in range(n): K = np.linalg.solve(R + B.T @ S @ B, B.T @ S @ A); S = Q + A.T @ S @ (A - B @ K); S = (S + S.T) / 2
    return K[0]


def true_lqr():
    E = torch.eye(6, dtype=torch.double) * 1e-5; o = torch.zeros(6, dtype=torch.double); z = torch.zeros(1, 6, dtype=torch.double); e = z[0, :1] + 1e-5
    A = ((step(E, o) - step(-E, o)) / 2e-5).T.numpy(); B = ((step(z, e) - step(z, -e)) / 2e-5).T.numpy()
    return riccati(A, B, np.diag([10, 100, 100, 1, 1, 1.]), np.array([[.1]]), 400)


@torch.no_grad()
def balance(ctrl, deg, n=100, T=10., dev='cpu'):
    n = max(4, n // QUICK)
    g = torch.Generator().manual_seed(5); x = torch.zeros(n, 6, dtype=torch.double); x[:, 1:3] = (torch.rand(n, 2, generator=g, dtype=torch.double) * 2 - 1) * math.radians(deg)
    H = [render(x.float().to(dev))] * 3; ok = torch.ones(n, dtype=torch.bool); tf = torch.full((n,), T)
    for t in range(round(T / DT)):
        u = ctrl(torch.stack(H[-3:], 1), x).cpu().double().clamp(-20, 20); x = step(x, u)
        bad = ok & ((x[:, 1:3].abs().amax(1) > .8) | (x[:, 0].abs() > 1)); tf[bad] = t * DT; ok &= ~bad; x[~ok] = 0
        if not ok.any(): break
        H = [*H[-2:], render(x.float().to(dev))]
    return ok.float().mean().item(), tf.median().item()


def goal(m, dev):
    with torch.no_grad(): return m.encode(render(torch.zeros(1, 3, 6, device=dev)))[0, -1]


def local_models(m, dev):
    """Linear models of the latent around the upright picture: the network's own derivative, and a fit to encoded clips."""
    zg = goal(m, dev); f = lambda z, a: m.pred(z[None], a[None])[0]
    J = torch.autograd.functional.jacobian(f, (zg, torch.zeros((), device=dev))); out = dict(derivative=(J[0].cpu().double().numpy(), J[1].cpu().double().numpy()[:, None]))
    S, A, Z = data(m, 8000, 1., dev); k = S[:, 2:-1, 1:3].abs().amax(-1) < .1; X = torch.cat([Z[:, :-1] - zg, A[:, 2:, None]], -1)[k].cpu().double(); Y = (Z[:, 1:] - zg)[k].cpu().double()
    X = torch.cat([X, torch.ones(len(X), 1, dtype=torch.double)], 1); M = torch.linalg.solve(X.T @ X + 1e-3 * len(X) * torch.eye(X.shape[1], dtype=torch.double) * 1e-2, X.T @ Y).T.numpy()
    out['fit'] = (M[:, :m.d], M[:, m.d:m.d + 1]); return zg, out


def latent_lqr(m, zg, AB, R, dev):
    K = torch.tensor(riccati(*AB, np.eye(m.d), np.array([[R]])), dtype=torch.float32, device=dev)
    return lambda I, x=None: -(m.encode(I)[:, -1] - zg) @ K


def plan(m, z0, zg, U, iters, lr, dev):
    U = U.clone().requires_grad_(); o = torch.optim.Adam([U], lr)
    for _ in range(iters):
        z = z0.expand(len(U), -1); c = 0
        for t in range(U.shape[1]): z = m.pred(z, 15 * torch.tanh(U[:, t])); c = c + (.002 if t < U.shape[1] - 8 else 1.) * (z - zg).pow(2).mean(-1)
        c = c + .002 * (15 * torch.tanh(U)).pow(2).mean(1); o.zero_grad(); c.sum().backward(); o.step()
    return U.detach(), c.detach()


def swingup(m, zg, hold, near_z, dev, trials=5, N=90, T=8.):
    if QUICK > 1: trials, N, T = 1, 30, .4
    for q in m.parameters(): q.requires_grad_(False)
    res = []
    for tr in range(trials):
        g = torch.Generator().manual_seed(tr); x = torch.zeros(1, 6, dtype=torch.double); x[0, 1:3] = math.pi + .05 * torch.randn(2, generator=g, dtype=torch.double)
        H = [render(x.float().to(dev))] * 3; low = 9.; up = 0; held = None
        z = m.encode(torch.stack(H, 1))[:, -1]; U = torch.randn(48, N, generator=g).to(dev) * .7; U, c = plan(m, z, zg, U, 200, .05, dev); U = U[c.argsort()[:8]]
        for t in range(round(T / DT)):
            I = torch.stack(H[-3:], 1); z = m.encode(I)[:, -1]
            if held is None and (z - zg).pow(2).mean().item() < near_z: held = t * DT
            if held is not None: u = hold(I)
            else:
                if U.shape[1] < 25: U = torch.cat([U, torch.zeros(len(U), 25 - U.shape[1], device=dev)], 1)
                U, c = plan(m, z, zg, U, 6, .03, dev); b = c.argmin(); u = (15 * torch.tanh(U[b, 0]))[None]; U = U[:, 1:]
            x = step(x, u.cpu().double().clamp(-20, 20)); d = math.degrees(wrap(x[0, 1:3]).abs().max()); low = min(low if t else 180., d); up = up + 1 if d < 15 else 0; H = [*H[-2:], render(x.float().to(dev))]
            if x[0, 0].abs() > 1.2: break
        res.append((round(low, 1), round(up * DT, 1), held))
    return res


def report(name, dev=None, log=print, swing=True):
    dev = dev or device(); m = load(name).to(dev); near = m.near; t0 = time.time(); p = probe(m, near, dev)
    for nm, nr in (('whole range', 0.), ('near upright', 1.)):
        if nm == 'whole range' and near == 1: continue
        S, A, Z = data(m, 2000, nr, dev); Y = feat(S[:, 2:]); P = p(Z); r2 = 1 - ((P - Y) ** 2).mean((0, 1)) / Y.var((0, 1)); E = state(P) - S[:, 2:]; E[..., 1:3] = wrap(E[..., 1:3])
        if nr == 0: log(f'{name} probe R2 x,s1,c1,s2,c2,v,w1,w2: ' + ' '.join(f'{v:.3f}' for v in r2.tolist()))
        else:
            k = S[:, 2:, 1:3].abs().amax(-1) < NEAR; e = E[k].pow(2).mean(0).sqrt().tolist()
            log(f'{name} near upright RMSE: x {e[0] * 1e3:.1f} mm, angles {math.degrees(e[1]):.2f} {math.degrees(e[2]):.2f} deg, v {e[3]:.3f} m/s, rates {e[4]:.2f} {e[5]:.2f} rad/s')
        T = 27; S, A, Z = data(m, 1000, nr, dev, T); z = Z[:, 0]; s = state(p(z)); q = []
        for t in range(T - 3):
            with torch.no_grad(): z = m.pred(z, A[:, 2 + t]); s = step(s, A[:, 2 + t])
            if t + 1 in (5, 10, 24): f = lambda e: math.degrees(wrap(e[:, 1:3] - S[:, 3 + t, 1:3]).abs().amax(1).median().item()); q.append(f'{(t + 1) * DT:.2f}s {f(state(p(z))):.1f}/{f(s):.1f}')
        log(f'{name} {nm} median angle error, world model / true physics from read state (deg): ' + ', '.join(q))
    K = torch.tensor(true_lqr(), dtype=torch.float32)
    log(f'{name} read state + known LQR: ' + str([(d, *[round(v, 2) for v in balance(lambda I, x: -state(p(m.encode(I)[:, -1])).cpu() @ K, d, dev=dev)]) for d in (1, 3, 5)]))
    zg, L = local_models(m, dev); best = None
    for kind, AB in L.items():
        for R in (.001, .01, .1, 1.):
            c = latent_lqr(m, zg, AB, R, dev); q = [(d, *[round(v, 2) for v in balance(c, d, dev=dev)]) for d in (1, 3, 5)]; log(f'{name} world model only, {kind}, R={R}: {q}'); sc = sum(v[1] * 100 + v[2] for v in q)
            if best is None or sc > best[0]: best = (sc, c, kind, R)
    if swing and near < 1:
        x = torch.zeros(400, 3, 6, device=dev); x[..., 1:3] = ((torch.rand(400, 1, 2, device=dev) * 2 - 1) * math.radians(3))
        with torch.no_grad(): nz = (m.encode(render(x))[:, -1] - zg).pow(2).mean(-1).median().item()
        log(f'{name} swing-up by planning in the world model, (closest deg, seconds upright at the end, hand-over time): {swingup(m, zg, best[1], nz, dev)}')
    log(f'{name}: checked in {time.time() - t0:.0f}s')


if __name__ == '__main__':
    for n in sys.argv[1:]: report(n, log=lambda s: print(s, flush=True))
