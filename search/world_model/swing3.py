"""Swing-up aimed at catchable arrivals. A small network learns from past outcomes whether the hold controller will catch from a latent;
the plan maximises that chance, and the same network decides when to hand over. Outcomes = did the picture still show it upright 2.4 s later."""
import sys,math,time,numpy as np,torch
from torch import nn
from swing2 import *
import swing2,catch
from torch.nn import functional as F
def outcomes(hold,X,T=60):
  x=X[:,2].clone();x[:,1:3]=wrap(x[:,1:3]);H=[render(X[:,j].float()) for j in range(3)];ok=torch.ones(len(x),dtype=torch.bool)
  for t in range(T):
    i=ok.nonzero()[:,0]
    if len(i)==0:break
    with torch.no_grad():u=torch.cat([hold(torch.stack([h[j] for h in H[-3:]],1)) for j in i.split(500)]).double().clamp(-20,20)
    y=step(x[i],u);x[i]=y;ok[i]=(y[:,1:3].abs().amax(1)<.8)&(y[:,0].abs()<1.05);h=H[-1].clone();h[i]=render(x[i].float());H=[*H[-2:],h]
  return ok
def spread(n,seed):
  g=torch.Generator().manual_seed(seed);r=lambda *s:torch.randn(*s,generator=g,dtype=torch.double);s=torch.exp(torch.rand(n,1,generator=g,dtype=torch.double)*2.2-1.)
  x=r(n,6)*torch.tensor([.3,.06,.06,.3,.6,.6],dtype=torch.double)*s;x[:,0]=x[:,0].clamp(-.7,.7);X=[x]
  for _ in range(2):X.append(step(X[-1],torch.zeros(n,dtype=torch.double)))
  return torch.stack(X,1)
class Judge:
  def __init__(s,d):s.n=nn.Sequential(nn.Linear(d,128),nn.SiLU(),nn.Linear(128,128),nn.SiLU(),nn.Linear(128,1));s.Z=[];s.Y=[]
  def add(s,Z,Y):s.Z.append(Z);s.Y.append(Y.float())
  def fit(s,steps=1200):
    Z=torch.cat(s.Z);Y=torch.cat(s.Y);tr=torch.arange(len(Z))%8!=0;p=[*s.n.parameters()]
    for q in p:q.requires_grad_(True)
    o=torch.optim.AdamW(p,1.5e-3,weight_decay=1e-2);zt,yt=Z[tr],Y[tr];hi=(yt>.5).nonzero()[:,0];lo=(yt<.5).nonzero()[:,0]
    for n in range(steps):
      i=torch.cat([hi[torch.randint(len(hi),(128,))],lo[torch.randint(len(lo),(128,))]]);l=F.binary_cross_entropy_with_logits(s.n(zt[i]+.01*torch.randn(256,Z.shape[1]))[:,0],yt[i]);o.zero_grad();l.backward();o.step()
    for q in p:q.requires_grad_(False)
    v=s.n(Z[~tr])[:,0]>0;y=Y[~tr]>.5;return f'{len(Z)} outcomes, held-out: caught recognised {(v&y).sum()/y.sum():.2f}, misses recognised {(~v&~y).sum()/(~y).sum():.2f}'
  def __call__(s,z):return s.n(z)[...,0]
class Aim(Planner):
  def cost(s,z0,V):
    z=z0;U=s.UM*torch.tanh(V);N=V.shape[1];c=0;L=[]
    for t in range(N):
      z=s.m.pred(z,U[:,t]);k=s.h(z);G=((k[...,:5]-s.g).pow(2)*s.wp).sum(-1)+(k[...,5:].pow(2)*s.wv).sum(-1);c=c+20*torch.relu(k[...,0].abs()-.75).pow(2)
      if N-1-t<8:c=c+G+.3*torch.log1p(G/.02)
      else:c=c+.003*G
      if N-1-t<6:j=F.softplus(-s.j(z));L.append(j)
    J=torch.stack(L,1);return c+s.wj*J.mean(1)+.001*U.pow(2).mean(1)+.0002*(U[:,1:]-U[:,:-1]).pow(2).mean(1),J
def fly(pl,hold,V0,n,noise,iters,seed,N,T,p=.7,plan_until=None):
  g=torch.Generator().manual_seed(seed);r=lambda *s:torch.randn(*s,generator=g,dtype=torch.double);m=pl.m
  x=r(n,6)*torch.tensor([.02,.03,.03,.02,.05,.05],dtype=torch.double);x[:,1:3]+=math.pi;H=[render(x.float())]*3;V=V0[torch.arange(n)%len(V0)].clone()+.02*r(n,V0.shape[1]).float()*(noise>0)
  Z,A,S=[],[],[];on=torch.full((n,),-1);ok=torch.ones(n,dtype=torch.bool);L=torch.full((n,),T);up=torch.zeros(n);th=math.log(p/(1-p))
  for t in range(T):
    I=torch.stack(H[-3:],1)
    with torch.no_grad():z=m.encode(I)[:,-1];go=(on<0)&(pl.j(z)>th)&(t>25);on[go]=t;uh=hold(I) if (on>=0).any() else torch.zeros(n)
    f=(on<0)&ok;u=torch.zeros(n)
    if f.any() and t<N+30:V[f],_,_=pl.solve(z[f],V[f],iters,.05);u=pl.UM*torch.tanh(V[:,0])
    if V.shape[1]>16:V=V[:,1:]
    else:V=torch.cat([V[:,1:],V[:,-1:]*0],1)
    u=torch.where(on>=0,uh,u+noise*r(n).float()).clamp(-20,20);Z.append(z);A.append(u);S.append(x.clone());x=step(x,u.double());bad=ok&(x[:,0].abs()>1.1);L[bad]=t+1;ok&=~bad;x[~ok]=0;x[~ok,1:3]=math.pi;up=torch.where(wrap(x[:,1:3]).abs().amax(1)<.35,up+.04,torch.zeros(n));H=[*H[-2:],render(x.float())]
  return torch.stack(Z,1),torch.stack(A,1),L,torch.stack(S,1),on,up
if __name__=='__main__':
  rounds=int(sys.argv[1]);torch.set_num_threads(2);t0=time.time();q=torch.load(sys.argv[2]);p0,_=catch.setup('mix3',sys.argv[2]);m,h=p0.m,p0.h;pl=Aim(m,h);pl.wj=0.;hold=catch.hold_of('near3');P,zg=q['P'],q['zg'];D=q['D'][-12:];V=q['V'];N=V.shape[1];bz,bu,_=broad(m,3000,.4)
  J=pl.j=Judge(m.d);X=spread(3000,1);J.add(torch.cat([m.encode(render(x.float()))[:,-1] for x in X.split(250)]).detach(),outcomes(hold,X))
  sa,ga,_=torch.load('arrivals.pt',weights_only=False);J.add(torch.cat([m.encode(render(x.float()))[:,-1] for x in sa.split(250)]).detach(),outcomes(hold,sa));say('judge:',J.fit(2500),f'{time.time()-t0:.0f}s');pl.wj=.5
  hang=torch.zeros(1,3,6);hang[...,1:3]=math.pi;z0=m.encode(render(hang))[:,-1].detach();best=-1
  for k in range(rounds):
    new=nn.functional.interpolate(torch.randn(16,1,N//5+2)*.9,size=N,mode='linear')[:,0];cand=torch.cat([V,V+.12*torch.randn_like(V),new]);W_,c,G=pl.solve(z0.expand(len(cand),-1),cand,120,.08);o=c.argsort();V=W_[o[:12]]
    T=N+65;Z,A,L,S,on,up=fly(pl,hold,V[:6],24,.3*(k%2),6,k,N,T);s=(up>=2.)
    e=torch.where(on>=0,torch.minimum(on+12,L),torch.minimum(L,torch.tensor(N+25)));D.append((Z,A,e))
    i=(on>=0).nonzero()[:,0]
    if len(i):J.add(Z[i,on[i]],s[i]);J.add(Z[i,(on[i]-1).clamp(min=0)],s[i])
    sx=torch.stack([S[a,t-2:t+1] for a in range(24) for t in range(45,int(e[a]),4)]);sz=torch.stack([Z[a,t] for a in range(24) for t in range(45,int(e[a]),4)]);gp=pl.gap(sz)<.3
    if gp.any():J.add(sz[gp],outcomes(hold,sx[gp]))
    say(f'round {k}: imagined catch chance {torch.exp(-G[o[:6]]).median().item():.2f} | real: handed over {(on>=0).float().mean().item():.2f}, swung up and held >=2 s {s.float().mean().item():.2f} | {time.time()-t0:.0f}s')
    if s.float().mean().item()>=best:best=s.float().mean().item();torch.save(dict(f={a:b.clone() for a,b in m.f.state_dict().items()},V=V,D=D,zg=zg,P=P,j=J.n.state_dict()),'swing3_mix3.pt')
    say('  refit',refit(m,(bz,bu),D[-16:],P,zg,500),'judge',J.fit(700))
