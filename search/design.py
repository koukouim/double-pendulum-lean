import sympy as sp,numpy as np,json
from fractions import Fraction as F
from scipy.linalg import solve_continuous_are as care,solve_continuous_lyapunov as lyap
# 台車＋質点2個の二重倒立振子。角度は鉛直上向きからの絶対角
t=sp.symbols('t');M,m1,m2,l1,l2,g=sp.symbols('M m1 m2 l1 l2 g',positive=True)
x,a,b=[sp.Function(n)(t) for n in('x','a','b')];u=sp.symbols('u')
q=[x,a,b];dq=[sp.diff(i,t) for i in q]
X1=x+l1*sp.sin(a);Y1=l1*sp.cos(a);X2=X1+l2*sp.sin(b);Y2=Y1+l2*sp.cos(b)
d=lambda e:sp.diff(e,t)
T=M*d(x)**2/2+m1*(d(X1)**2+d(Y1)**2)/2+m2*(d(X2)**2+d(Y2)**2)/2;V=g*(m1*Y1+m2*Y2);L=sp.expand(T-V)
eq=[sp.simplify(d(sp.diff(L,dq[i]))-sp.diff(L,q[i])-(u if i==0 else 0)) for i in range(3)]
Q=sp.symbols('q0:3');W=sp.symbols('w0:3');Z=sp.symbols('z0:3')
sub=lambda e:e.subs({sp.diff(q[i],t,2):Z[i] for i in range(3)}).subs({dq[i]:W[i] for i in range(3)}).subs({q[i]:Q[i] for i in range(3)})
eq=[sp.expand(sub(e)) for e in eq]
MM=sp.simplify(sp.Matrix(3,3,lambda i,j:sp.diff(eq[i],Z[j])));h=sp.simplify(sp.Matrix(eq).subs({z:0 for z in Z}))  # MM z + h = 0
print('M(q)=',MM);print('h=',h)
z0={**{s:0 for s in Q},**{s:0 for s in W}}
par={M:1,m1:sp.Rational(1,5),m2:sp.Rational(1,5),l1:sp.Rational(1,2),l2:sp.Rational(1,2),g:sp.Rational(49,5)}
M0=MM.subs(z0).subs(par);H0=h.jacobian(Q).subs(z0).subs(par)
hh=h.subs(u,0);A21=-M0.inv()*hh.jacobian(Q).subs(z0).subs(par);B2=M0.inv()*sp.Matrix([1,0,0])
A=sp.zeros(6);A[:3,3:]=sp.eye(3);A[3:,:3]=A21;B=sp.zeros(6,1);B[3:,0]=B2
sp.pprint(A);sp.pprint(B.T)
An,Bn=[np.array(m.tolist(),float) for m in(A,B)]
print('open-loop eig',np.round(np.linalg.eigvals(An),3))
C=np.vstack([np.linalg.matrix_power(An,i)@Bn for i in range(6)]).reshape(6,6);print('ctrb rank',np.linalg.matrix_rank(np.hstack([np.linalg.matrix_power(An,i)@Bn for i in range(6)])))
Cn=np.eye(3,6);print('obsv rank',np.linalg.matrix_rank(np.vstack([Cn@np.linalg.matrix_power(An,i) for i in range(6)])))
Qc=np.diag([10,100,100,1,1,1.]);R=np.array([[.1]])
P=care(An,Bn,Qc,R);K=np.linalg.solve(R,Bn.T@P);print('K',K,'eig',np.linalg.eigvals(An-Bn@K))
Wn=np.diag([0,0,0,.1,.1,.1])+np.eye(6)*1e-3;Vn=np.diag([1e-3]*3)
S=care(An.T,Cn.T,Wn,Vn);Lk=S@Cn.T@np.linalg.inv(Vn);print('L',Lk,'eig',np.linalg.eigvals(An-Lk@Cn))
json.dump(dict(A=[[str(v) for v in r] for r in A.tolist()],B=[str(v) for v in B]),open('sys.json','w'))
np.savez('d.npz',A=An,B=Bn,C=Cn,P=P,K=K,S=S,L=Lk,Q=Qc,R=R,W=Wn,V=Vn)
import pickle;pickle.dump((sp.srepr(MM),sp.srepr(h)),open('eom.pkl','wb'))
