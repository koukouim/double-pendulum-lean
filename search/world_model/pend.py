"""Cart double pendulum (same constants as part 4) and its camera, batched in PyTorch. Runs on mps, cuda or cpu."""
import math, torch
G, L, DT = 9.8, .5, .04


def deriv(s, u):
    x, a, b, v, p, q = s.unbind(-1); s1, s2 = .4, .2
    ca, cb, sa, sb, c, e = a.cos(), b.cos(), a.sin(), b.sin(), (a - b).cos(), (a - b).sin()
    m00, m01, m02 = 1.4, s1 * L * ca, s2 * L * cb
    m11, m12, m22 = s1 * L * L, s2 * L * L * c, s2 * L * L
    h0 = u + s1 * L * p * p * sa + s2 * L * q * q * sb
    h1 = G * s1 * L * sa - s2 * L * L * q * q * e
    h2 = G * s2 * L * sb + s2 * L * L * p * p * e
    # eliminate the cart, then solve the 2x2 system
    A, B, D = m11 - m01 * m01 / m00, m12 - m01 * m02 / m00, m22 - m02 * m02 / m00
    r1, r2 = h1 - m01 * h0 / m00, h2 - m02 * h0 / m00
    det = A * D - B * B; al, be = (D * r1 - B * r2) / det, (A * r2 - B * r1) / det
    return torch.stack([v, p, q, (h0 - m01 * al - m02 * be) / m00, al, be], -1)


def step(s, u, n=8, T=DT):
    h = T / n
    for _ in range(n):
        a = deriv(s, u); b = deriv(s + h / 2 * a, u); c = deriv(s + h / 2 * b, u); d = deriv(s + h * c, u)
        s = s + h / 6 * (a + 2 * b + 2 * c + d)
    return s


def render(s, N=64, W=1.2):
    """(..., 6) -> (..., 3, N, N) in [0, 1]: cart, lower rod, upper rod."""
    sh = s.shape[:-1]; s = s.reshape(-1, 6); px = 2 * W / N
    t = -W + (torch.arange(N, device=s.device, dtype=s.dtype) + .5) * px; X, Y = t.view(1, 1, N), -t.view(1, N, 1)
    x, a, b = s[:, 0], s[:, 1], s[:, 2]; o = torch.zeros_like(x)
    x1, y1 = x + L * a.sin(), L * a.cos(); x2, y2 = x1 + L * b.sin(), y1 + L * b.cos()

    def seg(ax, ay, bx, by, r):
        ax, ay, bx, by = [v.view(-1, 1, 1) for v in (ax, ay, bx, by)]; dx, dy = bx - ax, by - ay
        k = (((X - ax) * dx + (Y - ay) * dy) / (dx * dx + dy * dy)).clamp(0, 1)
        d = ((X - ax - k * dx) ** 2 + (Y - ay - k * dy) ** 2 + 1e-12).sqrt()
        return (.5 + (r - d) / px).clamp(0, 1)
    I = torch.stack([seg(x - .1, o, x + .1, o, .06), seg(x, o, x1, y1, .04), seg(x1, y1, x2, y2, .04)], 1)
    return I.view(*sh, 3, N, N)


def sample(B, T, near, dev):
    """Random episodes with random forces. near = share of episodes that begin close to upright."""
    def go(B):
        r = lambda *s: torch.randn(*s, device=dev); U = lambda *s: torch.rand(*s, device=dev)
        s = torch.cat([U(B, 1) * 1.4 - .7, (U(B, 2) * 2 - 1) * math.pi, .8 * r(B, 1), 4 * r(B, 2)], 1); k = U(B)
        w = torch.exp(U(B, 1) * 2.5 - 2.5)  # mixes tiny and larger deviations from upright
        nr = torch.cat([U(B, 1) * 1.2 - .6, .25 * w * r(B, 2), .6 * w * r(B, 1), 1.5 * w * r(B, 2)], 1)
        hg = torch.cat([U(B, 1) * 1.2 - .6, math.pi + .2 * r(B, 2), .3 * r(B, 1), .5 * r(B, 2)], 1)
        s = torch.where((k < near)[:, None], nr, torch.where((k > 1 - .15 * (1 - near))[:, None], hg, s))
        amp = torch.exp(U(B) * 2 - 2); amp = torch.where(k < near, amp, torch.ones_like(amp))
        S, A, z, ok = [s], [], 8 * r(B), torch.ones(B, dtype=torch.bool, device=dev)
        for _ in range(T - 1):
            z = .7 * z + 7 * r(B); u = (amp * z - 8 * s[:, 0] - 5 * s[:, 3]).clamp(-20, 20); s = step(s, u, 4)
            S.append(s); A.append(u); ok &= (s[:, 0].abs() < 1.05) & (s[:, 4:].abs().amax(1) < 25)
        return torch.stack(S, 1)[ok], torch.stack(A, 1)[ok]
    S, A = go(int(B * 1.6) + 8)
    while len(S) < B: s, a = go(B); S, A = torch.cat([S, s]), torch.cat([A, a])
    return S[:B], A[:B]
