# 1 回の失敗の記録で、5 個の値を区別できるか。3 つの収支とエネルギーの収支で、係数の行列を比べる（測定誤差は入れない）
from relearn_demo import *
c=controller(NOM5);H,_=simulate(c,X0,AFTER,8.);n=len(H)-1;Y=H[:,1:7];U=H[:n,7];S=np.array([1,.4,.2,.05,.05])
Z=np.array([funcs(y)[0][0] for y in Y]);g=np.array([funcs(y)[1][0] for y in Y]);I=lambda f:np.concatenate([np.zeros((1,)+f.shape[1:]),np.cumsum(DT*(f[1:]+f[:-1])/2,0)]);G=I(g);cu=np.r_[0,np.cumsum(U)*DT]
p,a,b,v,A,B=Y.T;w=np.r_[0,np.cumsum(U*np.diff(p))];d1=I(A**2);d2=I((A-B)**2)
Em=v**2/2+A**2/8+np.cos(a)*v*A/2+4.9*np.cos(a);En=B**2/8+np.cos(b)*v*B/2+np.cos(a-b)*A*B/4+4.9*np.cos(b);E0=v**2/2
M,b0,Q,q0=[],[],[],[]
for i in range(n):
  for j in range(i+3,n+1,2):
    d=Z[j]-Z[i];J=G[j]-G[i];th=a[j]-a[i];r=th-(b[j]-b[i])
    M+=[[-(cu[j]-cu[i]),d[0]+d[1],d[2],0,0],[0,d[3]-J[0],d[4]-J[1],th,r],[0,0,d[5]-J[2],0,-r]];b0+=[-d[0],0,0]
    Q.append([-(w[j]-w[i]),Em[j]-Em[i],En[j]-En[i],d1[j]-d1[i],d2[j]-d2[i]]);q0.append(-(E0[j]-E0[i]))
for nm,X,y in(('3 つの収支',M,b0),('エネルギー',Q,q0)):
  X=np.array(X)*S;y=np.array(y);s=np.linalg.svd(X,compute_uv=0);t=np.ones(5);print(nm,'式',len(y),'ランク',np.linalg.matrix_rank(X),'特異値',s.round(3),'条件数',(s[0]/s[-1]).round(1),'最小/√本数',(s[-1]/np.sqrt(len(y))).round(4),'本当の値での残差の最大',abs(X@t-y).max().round(4))
  X2=X[:,3:];C=np.linalg.inv(X.T@X);print('   推定での c1 と c2 の相関',(C[3,4]/np.sqrt(C[3,3]*C[4,4])).round(3))
def energy_rows(Y,V):  # エネルギーの収支を、3 つの収支と同じ誤差の見込みで、係数の区間にする
  n=len(V);p,a,b,v,A,B=Y[:n+1].T;N=NB;sa,ca_,sb,cb,sd,cd=np.sin(a),np.cos(a),np.sin(b),np.cos(b),np.sin(a-b),np.cos(a-b);S=lambda s,e:abs(s)+e;v_,A_,B_=abs(v)+N[3],abs(A)+N[4],abs(B)+N[5];e2=N[1]+N[2]
  F0,e0=v**2/2,v_*N[3];Em=v**2/2+A**2/8+ca_*v*A/2+4.9*ca_;eM=v_*N[3]+A_*N[4]/4+(S(sa,N[1])*N[1]*v_*A_+S(ca_,N[1])*(N[3]*A_+N[4]*v_))/2+4.9*S(sa,N[1])*N[1]
  En=B**2/8+cb*v*B/2+cd*A*B/4+4.9*cb;eN=B_*N[5]/4+(S(sb,N[2])*N[2]*v_*B_+S(cb,N[2])*(N[3]*B_+N[5]*v_))/2+(S(sd,e2)*e2*A_*B_+S(cd,e2)*(N[4]*B_+N[5]*A_))/4+4.9*S(sb,N[2])*N[2]
  D1,D2=A**2,(A-B)**2;f1=2*A_*N[4];f2=2*(abs(A-B)+N[4]+N[5])*(N[4]+N[5]);cs=lambda f:np.r_[0,np.cumsum(DT*(f[1:]+f[:-1])/2)];J1,J2,K1,K2=cs(D1),cs(D2),cs(f1+INT*D1),cs(f2+INT*D2);w=np.r_[0,np.cumsum(V*np.diff(p))];tv=np.r_[0,np.cumsum(abs(np.diff(V)))]*N[0]
  M,q=[],[]
  for i in range(n):
    for j in range(i+3,n+1,2):
      c=np.array([-(w[j]-w[i]),Em[j]-Em[i],En[j]-En[i],J1[j]-J1[i],J2[j]-J2[i]]);e=np.array([tv[j-1]-tv[i]+(abs(V[i])+abs(V[j-1]))*N[0],eM[i]+eM[j],eN[i]+eN[j],K1[j]-K1[i],K2[j]-K2[i]]);d,de=F0[j]-F0[i],e0[i]+e0[j]
      M+=[c-e,-(c+e)];q+=[-(d-de),d+de]
  return np.array(M),np.array(q)
rng=np.random.default_rng(1);o=attempt(NOM5,start(rng),AFTER,rng);R={'3 つの収支':candidates(o['Y'],o['U']),'エネルギー':energy_rows(o['Y'],o['U'])}
for nm,r in R.items():print(nm,'残った候補',remain([r]).round(4).tolist(),'本当の値',bool((r[0]@v5(AFTER)<=r[1]+1e-9).all()))
