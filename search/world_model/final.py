import sys;from swing4 import *
def ready(ck,nm=0):
  pl,q=build(ck);J=Judge(pl.m.d);J.n.load_state_dict(q['j']);fs=[]
  for s in q['fs']:f=copy.deepcopy(pl.m.f);f.load_state_dict(s);fs.append(f)
  for a in [*fs,J.n]:
    for p in a.parameters():p.requires_grad_(False)
  pl.setup(fs,J);return pl,q,catch.hold_of('near3')
if __name__=='__main__':
  ck,n,T,tries,seed=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);torch.set_num_threads(2);pl,q,hold=ready(ck);t=time.time();torch.manual_seed(seed)
  Z,A,L,S,on,up,tr=fly(pl,hold,q['V'][:6],n,0.,6,seed,q['V'].shape[1],round(T/.04),tries=tries);w=up>=5.
  torch.save((S,A,L,on,up,tr),f'final_{seed}_{tries}.pt');say(f'{n} fresh starts, up to {tries} tries, {T:.0f}s: upright for the last 5 s: {w.sum().item()}/{n}; left the rail {(L<Z.shape[1]).sum().item()}; tries used by successes {tr[w].tolist()}; hand-over times {[round(o*.04,1) for o in on[w].tolist()]} | {time.time()-t:.0f}s')
