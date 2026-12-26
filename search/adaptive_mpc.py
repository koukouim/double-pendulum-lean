"""検査済みの制御器のまわりで計画を立てる MPC と、先読みの長さの表"""
import sys,re
from adaptive_model import *
_t=open(LEAN).read()
def _rd(n):
    b=re.search(r'def %s : [^=]*:=\s*!+\[(.*?)\]'%n,_t,re.S).group(1);return [[Fr(v.strip()) for v in r.split(',')] for r in b.split(';')]
Pq=_rd('P');Kq=_rd('K')[0]
Pf=np.array([[float(x) for x in r] for r in Pq]);K=np.array([float(k) for k in Kq]);LV=126.;Lc=np.linalg.cholesky(Pf).T
_X,_A,G,PL,ell=model(.5)
box0=np.array([[float(x) for x in s] for s in simple]);pn=box0.mean(1)
H=np.zeros((8,3))
for i in range(3):H[2*i:2*i+2,i]=ell
Nk=[np.linalg.matrix_power(PL,k) for k in range(900)]
eta=lambda a,b,k:abs(Nk[k][0,0])*a+abs(Nk[k][0,1])*b
S=_X(pn)[:,:6]
z_init=lambda x,q=pn:np.r_[np.linalg.solve(_X(q)[:,:6],x),0,0]
def eps0(x,z,box):
    e=np.array([abs(x-_X(p)@z) for p in itertools.product(*box)]).max(0);return e[[0,2,4]],e[[1,3,5]]
lim=((0,1.),(2,.2),(4,.2))
rowsX=[(_X(q)[r],b) for q in itertools.product(*box0) for r,b in lim]
class MPC:
    def __init__(s,N,box):
        s.N=N;pc=box.mean(1);dl=(box[:,1]-box[:,0])/2;Fc=_A(pc)+np.outer(G,K)
        dirs=[];sc=[]
        for i in range(3):
            d=_A(pc+np.eye(3)[i])-_A(pc);U,sv,Vt=np.linalg.svd(d);dirs.append(U[:,0]*sv[0]);sc.append(Vt[0])
        s.z0=cp.Parameter(8);s.et=cp.Parameter((max(N,1),3),nonneg=True);s.tail=cp.Parameter(nonneg=True);s.ref=cp.Parameter(max(N,1))
        s.c=cp.Variable(max(N,1));al=cp.Variable((max(N,1),3),nonneg=True);con=[];z=s.z0;Fp=[np.eye(8)]
        for _ in range(N):Fp.append(Fc@Fp[-1])
        g=[(al,dirs[i],i) for i in range(3)]+[(s.et,H[:,i],i) for i in range(3)]
        rad=lambda v,j:sum(abs(v@Fp[j-1-t]@d)*w[t,i] for t in range(j) for w,d,i in g) if j else 0
        for j in range(N):
            con.append(cp.abs(K@z+s.c[j])+rad(K,j)<=um)
            for i in range(3):con.append(al[j,i]>=dl[i]*(cp.abs(sc[i]@z)+rad(sc[i],j)))
            for v,b in rowsX:con.append(cp.abs(v@z)+rad(v,j)<=b)
            z=Fc@z+G*s.c[j]
        con.append(cp.norm(Lc@z)+sum(np.linalg.norm(Lc@Fp[N-1-t]@d)*w[t,i] for t in range(N) for w,d,i in g)+s.tail<=math.sqrt(LV))
        s.pb=cp.Problem(cp.Minimize(cp.sum_squares(s.c-s.ref)),con)
    def solve(s,z,a,b,k0=0,ref=None):
        s.z0.value=z;s.ref.value=np.zeros(max(s.N,1)) if ref is None else ref
        s.et.value=np.array([eta(a,b,k0+j) for j in range(max(s.N,1))])
        # after the horizon: total push of the fading estimation error on the certified ball (the argument of rad_succ in Lean)
        Q=np.abs(H.T@Pf@H);s.tail.value=sum(math.sqrt(eta(a,b,k0+s.N+i)@Q@eta(a,b,k0+s.N+i)) for i in range(60))
        try:s.pb.solve(solver=cp.CLARABEL)
        except Exception:return None
        return s.c.value if s.pb.status in('optimal','optimal_inaccurate') else None
shr=lambda f:np.c_[pn-(pn-box0[:,0])*f,pn+(box0[:,1]-pn)*f]
if __name__=='__main__':
    out={}
    for f in(1.,.5,.1):
        for N in(0,3,6,10,15,20):
            m=MPC(N,shr(f));lo_,hi_=0,8
            for _ in range(9):
                t=(lo_+hi_)/2;x=np.zeros(6);x[2]=x[4]=np.radians(t);z=z_init(x);a,b=eps0(x,z,shr(f))
                lo_,hi_=(t,hi_) if m.solve(z,a,b) is not None else(lo_,t)
            out[f,N]=lo_;print(f,N,round(lo_,2),flush=True)
    pickle.dump(out,open('adaptive_table.pkl','wb'))
