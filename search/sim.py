import numpy as np,json
c=json.load(open('cert.json'));fr=lambda X:np.array([[eval(v) for v in r] for r in X],float)
A,Acl,L,P,S,M=fr(c['A']),fr(c['Acl']),fr(c['L']),fr(c['P']),fr(c['S']),fr(c['M']);K=np.array([float(eval(v)) for v in c['K']]);B=np.array([float(eval(v)) for v in c['B']])
m0,m1,m2,l1,l2,g=1,.2,.2,.5,.5,9.8
def F(x,u):
  a,b,wa,wb=x[1],x[2],x[4],x[5];ca,cb,cd,sa,sb,sd=np.cos(a),np.cos(b),np.cos(a-b),np.sin(a),np.sin(b),np.sin(a-b)
  MM=np.array([[m0+m1+m2,l1*(m1+m2)*ca,l2*m2*cb],[l1*(m1+m2)*ca,l1**2*(m1+m2),l1*l2*m2*cd],[l2*m2*cb,l1*l2*m2*cd,l2**2*m2]])
  h=np.array([-l1*(m1+m2)*wa**2*sa-l2*m2*wb**2*sb-u,l1*(-g*(m1+m2)*sa+l2*m2*wb**2*sd),-l2*m2*(g*sb+l1*wa**2*sd)])
  return np.r_[x[3:],np.linalg.solve(MM,-h)]
def rk(f,x,dt):
  k1=f(x);k2=f(x+dt/2*k1);k3=f(x+dt/2*k2);k4=f(x+dt*k3);return x+dt/6*(k1+2*k2+2*k3+k4)
def run(x0,T,ctrl=True,dt=1e-3):
  X=[np.array(x0,float)]
  for _ in range(int(T/dt)):
    x=rk(lambda x:F(x,-K@x if ctrl else 0.),X[-1],dt);X.append(x)
    if not np.all(np.isfinite(x)) or abs(x[0])>1e3:break
  return np.array(X)
if __name__=='__main__':
  J=np.zeros((6,7));e=1e-6
  for i in range(6):
    v=np.zeros(6);v[i]=e;J[:,i]=(F(v,0)-F(-v,0))/2/e
  J[:,6]=(F(np.zeros(6),e)-F(np.zeros(6),-e))/2/e;print('jac err',abs(J[:,:6]-A).max(),abs(J[:,6]-B).max())
  for d in (1,3,5,8,10,12,14,15,16,17,18,20,25):
    r=np.radians(d);out=[]
    for s in((r,r),(r,-r),(r,0),(0,r)):
      X=run([0,*s,0,0,0],12);out.append((len(X)>11999 and np.abs(X[-1]).max()<1e-2,round(np.abs(X[:,0]).max(),2),round(np.abs(X[:,1:3]).max()*57.3,1)))
    print(d,out)
