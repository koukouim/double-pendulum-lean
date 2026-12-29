"""Swing-up with three copies of the latent prediction (each refitted on different draws). A plan must work in all of them.
The judge only decides when to hand over; it barely enters the plan, so the plan cannot game it. Missed? Plan again from where it is."""
import sys,math,time,copy,numpy as np,torch
from torch import nn
from torch.nn import functional as F
from swing2 import *
import swing2,catch
from swing3 import outcomes,spread,Judge
class Team(Planner):
  def setup(s,fs,j):s.fs=fs;s.j=j;s.K=len(fs);s.wj=.03
  def cost(s,z0,V):
    n,N=V.shape;U=s.UM*torch.tanh(V);tot=[];ends=[]
    for f in s.fs:
      z=z0;c=0;e=0
      for t in range(N):
        z=z+f(torch.cat([z,U[:,t,None]/10],-1));k=s.h(z);G=((k[:,:5]-s.g).pow(2)*s.wp).sum(-1)+(k[:,5:].pow(2)*s.wv).sum(-1);c=c+20*torch.relu(k[:,0].abs()-.75).pow(2)
        if N-1-t<8:c=c+G+.3*torch.log1p(G/.02);e=e+G/8
        else:c=c+.003*G
      c=c+s.wj*F.softplus(-s.j(z).clamp(max=3.));tot.append(c);ends.append(e)
    C=torch.stack(tot);E=torch.stack(ends);return C.mean(0)+.5*(C.amax(0)-C.mean(0))+.001*U.pow(2).mean(1)+.0002*(U[:,1:]-U[:,:-1]).pow(2).mean(1),E.amax(0)[:,None]
def plan_fresh(pl,z0,N,n,iters,keep=None):
  new=nn.functional.interpolate(torch.randn(n,1,N//5+2)*.9,size=N,mode='linear')[:,0]
  if keep is not None:new=torch.cat([keep,keep+.12*torch.randn_like(keep),new])
  V,c,E=pl.solve(z0.expand(len(new),-1),new,iters,.09);o=c.argsort();return V[o],E[o]
def fly(pl,hold,V0,n,noise,iters,seed,N,T,p=.7,tries=1,start=None):
  g=torch.Generator().manual_seed(seed);r=lambda *s:torch.randn(*s,generator=g,dtype=torch.double);m=pl.m
  x=r(n,6)*torch.tensor([.02,.03,.03,.02,.05,.05],dtype=torch.double);x[:,1:3]+=math.pi;H=[render(x.float())]*3;V=V0[torch.arange(n)%len(V0)].clone()
  Z,A,S=[],[],[];on=torch.full((n,),-1);ok=torch.ones(n,dtype=torch.bool);L=torch.full((n,),T);up=torch.zeros(n);th=math.log(p/(1-p));age=torch.zeros(n,dtype=torch.long);tr=torch.ones(n,dtype=torch.long)
  Vs=[v for v in V]
  for t in range(T):
    I=torch.stack(H[-3:],1)
    with torch.no_grad():z=m.encode(I)[:,-1];go=(on<0)&(pl.j(z)>th)&(pl.gap(z)<.15)&(age>20);on[go]=t;uh=hold(I) if (on>=0).any() else torch.zeros(n)
    u=torch.zeros(n);gap=pl.gap(z)
    # hand-over failed (picture shows it far from upright again) or time ran out: plan again
    for i in range(n):
      if ok[i] and tr[i]<tries and ((on[i]>=0 and gap[i]>2.) or (on[i]<0 and age[i]>N+12)):
        v,_=plan_fresh(pl,z[i:i+1],N,32,60);Vs[i]=v[0];age[i]=0;on[i]=-1;tr[i]+=1
    for w in {len(Vs[i]) for i in range(n) if on[i]<0 and ok[i]}:
      ix=[i for i in range(n) if on[i]<0 and ok[i] and len(Vs[i])==w];v,_,_=pl.solve(z[ix],torch.stack([Vs[i] for i in ix]),iters,.05)
      for a,i in enumerate(ix):u[i]=pl.UM*torch.tanh(v[a,0]);Vs[i]=v[a,1:] if w>16 else torch.cat([v[a,1:],v[a,-1:]*0])
    age+=1;u=torch.where(on>=0,uh,u+noise*r(n).float()).clamp(-20,20);Z.append(z);A.append(u);S.append(x.clone());x=step(x,u.double());bad=ok&(x[:,0].abs()>1.15);L[bad]=t+1;ok&=~bad;x[~ok]=0;x[~ok,1:3]=math.pi;up=torch.where(wrap(x[:,1:3]).abs().amax(1)<.35,up+.04,torch.zeros(n));H=[*H[-2:],render(x.float())]
  return torch.stack(Z,1),torch.stack(A,1),L,torch.stack(S,1),on,up,tr
def lat(m,X):
  with torch.no_grad():return torch.cat([m.encode(render(x.float()))[:,-1] for x in X.split(250)])
def build(ck):
  q=torch.load(ck,weights_only=False);p0,_=catch.setup('mix3',ck);pl=Team(p0.m,p0.h);return pl,q
if __name__=='__main__':
  rounds,out,seed=int(sys.argv[1]),sys.argv[3],int(sys.argv[4]);torch.set_num_threads(int(sys.argv[5]));t0=time.time();pl,q=build(sys.argv[2]);torch.manual_seed(seed);m=pl.m;hold=catch.hold_of('near3');P,zg=q['P'],q['zg'];D=q['D'][-14:];V=q['V'];N=V.shape[1];bz,bu,_=broad(m,3000,.4)
  J=Judge(m.d);X=spread(3500,seed+1);J.add(lat(m,X),outcomes(hold,X));sa,_,_=torch.load('arrivals.pt',weights_only=False);J.add(lat(m,sa),outcomes(hold,sa));say('judge:',J.fit(2500),f'{time.time()-t0:.0f}s')
  pl.setup([copy.deepcopy(m.f) for _ in range(3)],J);hang=torch.zeros(1,3,6);hang[...,1:3]=math.pi;z0=lat(m,hang.double());best=-1
  def refit_all(st):
    r=[]
    for a in range(3):torch.manual_seed(1000*a+int(time.time()*0)+len(D)*7+seed);m.f=pl.fs[a];r.append(refit(m,(bz,bu),D[-16:],P,zg,st)[2])
    return np.round(r,4)
  say('refit',refit_all(500))
  for k in range(rounds):
    V,E=plan_fresh(pl,z0,N,24,100,V[:10]);V=V[:12];T=N+65
    Z,A,L,S,on,up,_=fly(pl,hold,V[:6],24,.3*(k%2),5,seed*100+k,N,T);s=up>=2.;e=torch.where(on>=0,torch.minimum(on+12,L),torch.minimum(L,torch.tensor(N+25)));D.append((Z,A,e))
    it=[(a,t) for a in range(24) for t in range(45,int(e[a]),3) if pl.gap(Z[a,t])<.3]
    if it:J.add(torch.stack([Z[a,t] for a,t in it]),outcomes(hold,torch.stack([S[a,t-2:t+1] for a,t in it])))
    b=torch.stack([pl.gap(Z[a,30:max(31,int(e[a]))]).min() for a in range(24)]);say(f'round {k}: imagined worst-of-3 end gap {E[:6].median().item():.3f} | real gap median {b.median().item():.3f} | handed over {(on>=0).float().mean().item():.2f}, swung up and held >=2 s {s.float().mean().item():.2f} | {time.time()-t0:.0f}s')
    sc=s.float().mean().item()-b.median().item()
    if sc>=best:best=sc;torch.save(dict(fs=[{a:c.clone() for a,c in f.state_dict().items()} for f in pl.fs],f=pl.fs[0].state_dict(),V=V,D=D[-20:],zg=zg,P=P,j=J.n.state_dict(),h=None),out)
    say('  refit',refit_all(350),'judge',J.fit(600))
