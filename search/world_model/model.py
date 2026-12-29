import torch, torch.nn as nn
from torch.nn import functional as F


class WorldModel(nn.Module):
    """k frames -> latent z; z, force -> next z; z -> frames t and t-2 (training only)."""
    def __init__(s, k=3, d=32, c=16, h=384):
        super().__init__(); s.cfg = dict(k=k, d=d, c=c, h=h); s.k, s.d, a = k, d, nn.SiLU
        s.conv = nn.Sequential(nn.Conv2d(3, c, 4, 2, 1), a(), nn.Conv2d(c, 2 * c, 4, 2, 1), a(), nn.Conv2d(2 * c, 3 * c, 4, 2, 1), a(),
                               nn.Conv2d(3 * c, 3 * c, 4, 2, 1), a(), nn.Flatten(), nn.Linear(48 * c, 8 * c), nn.LayerNorm(8 * c))
        s.head = nn.Sequential(nn.Linear(8 * c * k, h), a(), nn.Linear(h, h), a(), nn.Linear(h, d))
        s.f = nn.Sequential(nn.Linear(d + 1, h), a(), nn.Linear(h, h), a(), nn.Linear(h, d))
        U = lambda i, o: nn.ConvTranspose2d(i, o, 4, 2, 1)
        s.up = nn.Sequential(nn.Linear(d, h), a(), nn.Linear(h, 48 * c), a(), nn.Unflatten(1, (3 * c, 4, 4)),
                             U(3 * c, 3 * c), a(), U(3 * c, 2 * c), a(), U(2 * c, 2 * c), a(), U(2 * c, 6))

    def encode(s, I):
        """B,T,3,N,N -> latents for t >= 2, whatever k is, so that models with different k see the same times."""
        B, T = I.shape[:2]; e = s.conv(I.reshape(-1, *I.shape[2:]) * 4).view(B, T, -1)
        return s.head(torch.cat([e[:, 2 - j:T - j] for j in range(s.k)], -1))

    def pred(s, z, a): return z + s.f(torch.cat([z, a[..., None] / 10], -1))


def loss_fn(m, I, A, ramp):
    B, T = I.shape[:2]; z = m.encode(I); p = [z[:, 0]]
    for t in range(T - 3): p.append(m.pred(p[-1], A[:, 2 + t]))
    p = torch.stack(p, 1); ar = torch.arange(B, device=I.device); rec = 0
    for q in (z, z, p, p):
        i = torch.randint(0, T - 2, (B,), device=I.device); y = m.up(q[ar, i]); tgt = torch.cat([I[ar, i + 2], I[ar, i]], 1)
        rec = rec + F.binary_cross_entropy_with_logits(y, tgt) * 6 / 4
    pr = F.mse_loss(p[:, 1:], z[:, 1:]) + F.mse_loss(m.pred(z[:, :-1], A[:, 2:]), z[:, 1:])
    y = z.reshape(-1, m.d); mu = y.mean(0); y = y - mu; c = y.T @ y / (len(y) - 1)
    cov = (c - torch.eye(m.d, device=I.device)).pow(2).sum() / m.d + mu.pow(2).mean()
    return 20 * rec + .5 * ramp * pr + .05 * cov, dict(rec=rec, pred=pr, cov=cov)
