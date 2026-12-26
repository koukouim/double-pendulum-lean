from sim import *
z=np.load('d.npz')
C=np.eye(3,6)
def runo(x0,T,Lg,noise=0.,proc=0.,dt=1e-3,seed=0,xh0=None,ctrl='est',naive=False):
  r=np.random.default_rng(seed);x=np.array(x0,float);h=np.zeros(6) if xh0 is None else np.array(xh0,float);X=[x];H=[h];U=[];Y=[]
  yp=None;df=np.zeros(3)
  for k in range(int(T/dt)):
    y=C@x+noise*r.standard_normal(3)
    if naive:
      if yp is not None:df=(y-yp)/dt
      yp=y;u=-K@np.r_[y,df]
    else:u=-K@h
    u=float(np.clip(u,-200,200));w=proc*np.sqrt(dt)*np.r_[0,0,0,r.standard_normal(3)]
    x=rk(lambda s:F(s,u),x,dt)+w
    if not naive:h=h+dt*(A@h+B*u+Lg@(y-C@h))
    X.append(x);H.append(h);U.append(u);Y.append(y)
    if abs(x[0])>20 or not np.all(np.isfinite(x)):break
  return map(np.array,(X,H,U,Y))
if __name__=='__main__':
  from scipy.signal import place_poles
  Lf=place_poles(A.T,C.T,[-30,-32,-34,-36,-38,-40]).gain_matrix.T
  r=np.radians
  for d in(1,2,3,4,5,6,8):
    print(d,[ (len(X:=list(runo([0,r(a*d),r(b*d),0,0,0],10,L))[0])>9999, round(np.abs(X[-1]).max(),4),round(np.abs(X[:,0]).max(),2)) for a,b in((1,1),(1,-1))])
  dt=1e-3
  for nm,G in(('kalman',L),('fast',Lf)):
    X,H,U,Y=runo([0,r(2),r(2),0,0,0],20,G,noise=1e-3/np.sqrt(1)*3,proc=.02)
    k=len(X)//2;print(nm,len(X),'rms ang deg',np.degrees(X[k:,1:3].std(0)),'rms u',U[k:].std(),'est err w',(X-H)[k:,4:].std(0))
  X,H,U,Y=runo([0,r(2),r(2),0,0,0],20,L,noise=3e-3,proc=.02,naive=True);print('naive',len(X),'rms u',U[len(U)//2:].std(),np.degrees(X[len(X)//2:,1:3].std(0)))
