# 成功率の表：初期角度のずれ、質量とモータの力の誤差。使い方: python hjb_swing.py [回数] [並列の番号 並列数]
import sys
from hjb_control import *
def plant(p):  # 台車, おもり 2 個, 力の倍率
  M0,m1,m2,kF=p;L=.5;m=m1+m2
  def fp(x,uu):
    a,b_,al,be=x[1],x[2],x[4],x[5];c1,s1,c2,s2,cd,sd=np.cos(a),np.sin(a),np.cos(b_),np.sin(b_),np.cos(a-b_),np.sin(a-b_)
    M=np.array([[M0+m,m*L*c1,m2*L*c2],[m*L*c1,m*L*L,m2*L*L*cd],[m2*L*c2,m2*L*L*cd,m2*L*L]]);r=np.array([kF*uu+m*L*al**2*s1+m2*L*be**2*s2,m*G*L*s1-m2*L*L*be**2*sd,m2*G*L*s2+m2*L*L*al**2*sd]);return np.r_[x[3:],np.linalg.solve(M,r)]
  def st(x,uu,dt):a=fp(x,uu);b=fp(x+dt/2*a,uu);c=fp(x+dt/2*b,uu);d=fp(x+dt*c,uu);return x+dt/6*(a+2*b+2*c+d)
  st.f=fp;return st
NOM=(1,.2,.2,1);q=np.array([.1,.7,-2.,.3,1.2,-3.]);assert abs(plant(NOM).f(q,4.)-ff(q,4.)).max()<1e-9
if __name__=='__main__':
  n,part,of=(list(map(int,sys.argv[1:]))+[30,0,1][len(sys.argv)-1:])[:3];h=make();z=load_plan()
  for i in range(part,n,of):
    for kind,v in(('init',10),('init',20),('par',.05),('par',.15)):
      r=np.random.default_rng(1000+i);y=X0.copy();p=NOM
      if kind=='init':y[1:3]+=np.radians(r.uniform(-v,v,2))
      else:p=tuple(np.array(NOM)*(1+r.uniform(-v,v,4)))
      H,ok,fail,_,_=run(h,y,z,T=12.,plant=plant(p));V=H[np.isfinite(H[:,8]),8]
      print(kind,v,i,'成功' if ok and abs(H[:,1]).max()<1 else '失敗','台車',round(abs(H[:,1]).max(),3),'力',round(abs(H[:,7]).max(),2),'Vの最大の増え',round(np.diff(V).max(),4),flush=True)
