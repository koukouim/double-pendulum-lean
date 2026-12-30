import argparse, json, math, time, torch
from pend import sample, render
from model import WorldModel, loss_fn


def device(): return 'mps' if torch.backends.mps.is_available() else 'cuda' if torch.cuda.is_available() else 'cpu'


def train(name, minutes, k=3, d=32, c=16, h=384, near=.5, T=12, batch=64, lr=1.5e-3, dev=None, log=print):
    dev = dev or device(); torch.manual_seed(0); m = WorldModel(k, d, c, h).to(dev); m.near = near
    o = torch.optim.AdamW(m.parameters(), lr, weight_decay=1e-5); t0 = last = time.time(); n = 0
    log(f'{name}: {dev}, {sum(p.numel() for p in m.parameters()) / 1e6:.2f} M parameters')
    while (el := time.time() - t0) < minutes * 60:
        fr = el / (minutes * 60)
        for g in o.param_groups: g['lr'] = lr * min(1, (n + 1) / 300) * (.5 * (1 + math.cos(math.pi * fr)) + .005)
        with torch.no_grad(): S, A = sample(batch, T, near, dev); I = render(S)
        l, q = loss_fn(m, I, A, min(1, n / 1000)); o.zero_grad(); l.backward()
        gn = torch.nn.utils.clip_grad_norm_(m.parameters(), 2.); o.step(); n += 1
        if n % 200 == 0:
            if not math.isfinite(l.item()): raise RuntimeError(f'{name}: loss is not finite at step {n}')
            log(f'{name} step {n} {time.time() - t0:.0f}s ' + ' '.join(f'{a} {b.item():.4f}' for a, b in q.items()))
        if time.time() - last > 300: save(m, name); last = time.time()
    save(m, name); log(f'{name}: done, {n} steps'); return m


def save(m, name): torch.save(dict(cfg=m.cfg, near=m.near, state={k: v.cpu() for k, v in m.state_dict().items()}), f'{name}.pt')
def load(name):
    q = torch.load(f'{name}.pt', map_location='cpu'); m = WorldModel(**q['cfg']); m.load_state_dict(q['state']); m.near = q['near']; return m.eval()


if __name__ == '__main__':
    p = argparse.ArgumentParser(); p.add_argument('name'); p.add_argument('--minutes', type=float, default=1)
    for a, t, v in (('k', int, 3), ('d', int, 32), ('c', int, 16), ('h', int, 384), ('near', float, .5), ('T', int, 12), ('batch', int, 64)): p.add_argument('--' + a, type=t, default=v)
    a = vars(p.parse_args()); train(a.pop('name'), a.pop('minutes'), log=lambda s: print(s, flush=True), **a)
