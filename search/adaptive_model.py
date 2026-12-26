"""質量とモータの力に誤差がある二重倒立振子：離散時間モデル、フィルタ、制御器の探索、厳密な有理数の行列"""
import numpy as np,cvxpy as cp,itertools,warnings,time,pickle;warnings.filterwarnings('ignore')
from scipy.linalg import solve_discrete_are as dare, solve_discrete_lyapunov as dlyap
T=.02;g=9.8;l=.5;Phi=np.array([[1,T],[0,1]]);Ga=np.array([T*T/2,T]);c2=np.array([1.,0]);I=np.eye(2)
um,pm,th=20.,1.,np.radians(12)
def model(pole):
    a=2-2*pole;ell=np.array([a,(pole**2-1+a)/T]);PL=Phi-np.outer(ell,c2)
    al,be=np.linalg.solve(np.c_[ell,PL@ell],Ga);M=al*I+be*PL
    def X(p):
        S=np.zeros((6,8));h=g/l*M
        S[0:2,0:2]=I;S[0:2,6:8]=p[0]*I;S[0:2,2:4]=-p[1]*g*M
        S[2:4,2:4]=I+(p[2]+p[1])*h;S[2:4,4:6]=(1-p[2])*h;S[2:4,6:8]=-p[0]/l*I
        S[4:6,4:6]=I+p[2]*h;S[4:6,2:4]=-p[2]*h
        return S
    def Az(p):
        S=X(p);A=np.zeros((8,8))
        for i in range(4):A[2*i:2*i+2,2*i:2*i+2]=PL
        for i in range(3):A[2*i:2*i+2]+=np.outer(ell,S[2*i])
        return A
    G=np.zeros(8);G[6:]=Ga
    return X,Az,G,PL,ell
def plant(p,x,u):
    a=np.array([p[0]*u-p[1]*g*x[2],(g*x[4]+p[2]*g*(x[2]-x[4])+p[1]*g*x[2]-p[0]*u)/l,g*p[2]*(x[4]-x[2])/l])
    return np.concatenate([Phi@x[2*i:2*i+2]+Ga*a[i] for i in range(3)])
def pbox(e,em=None):
    em=e if em is None else em
    return np.array([[(1-e)/(1+em),(1+e)/(1-em)],[.4*(1-em)/(1+em),.4*(1+em)/(1-em)],[1+(1-em)/(1+em),1+(1+em)/(1-em)]])
def synth(pole,box,lam,D):
    X,Az,G,PL,_=model(pole);V=list(itertools.product(*box));Di=np.linalg.inv(D);n=8
    Q=cp.Variable((n,n),symmetric=True);Y=cp.Variable((1,n));ga=cp.Variable();con=[Q>>1e-7*np.eye(n)]
    for p in V:
        W=(D@Az(p)@Di)@Q+(D@G)[:,None]@Y
        con.append(cp.bmat([[lam**2*Q,W.T],[W,Q]])>>0);S=X(p)@Di
        for r,b in((0,pm),(2,th),(4,th)):con.append(S[r]@Q@S[r]/b**2<=1)
    con.append(cp.bmat([[Q,Y.T/um],[Y/um,np.eye(1)]])>>0)
    z0=np.zeros(n);z0[2]=z0[4]=np.radians(1);z0=D@z0;con.append(Q>>ga*np.outer(z0,z0))
    pr=cp.Problem(cp.Maximize(ga),con)
    try:pr.solve(solver=cp.CLARABEL)
    except Exception:return None
    if Q.value is None or ga.value is None or ga.value<1e-4:return None
    q=(Q.value+Q.value.T)/2
    if np.linalg.eigvalsh(q).min()<=0:return None
    P=D.T@np.linalg.inv(q)@D;P=(P+P.T)/2;K=(Y.value@np.linalg.inv(q)@D)[0]
    Lc=np.linalg.cholesky(P).T;Li=np.linalg.inv(Lc)
    return P,K,np.sqrt(ga.value),max(np.linalg.norm(Lc@(Az(p)+np.outer(G,K))@Li,2) for p in V)
def nominal(pole):
    X,Az,G,PL,_=model(pole);pn=(1,.4,2);A=Az(pn);S=X(pn)
    Qx=S.T@np.diag([10,.1,100,1,100,1.])@S+1e-3*np.eye(8)
    Pr=dare(A,G[:,None],Qx,np.array([[.01]]));K=-(G@Pr@A)/(.01+G@Pr@G)
    P=dlyap((A+np.outer(G,K)).T,Qx);D=np.linalg.cholesky((P+P.T)/2).T;z=np.zeros(8);z[2]=z[4]=np.radians(1)
    return D/np.linalg.norm(D@z)*3,np.linalg.cond(P)
from fractions import Fraction as Fr
import math,os
def exact(pole):
    T=Fr(1,50);g=Fr(49,5);l=Fr(1,2);a=2-2*pole;ell=[a,(pole**2-1+a)/T];PL=[[1-ell[0],T],[-ell[1],Fr(1)]];Ga=[T*T/2,T]
    v=[PL[0][0]*ell[0]+PL[0][1]*ell[1],PL[1][0]*ell[0]+PL[1][1]*ell[1]]
    det=ell[0]*v[1]-ell[1]*v[0];al=(Ga[0]*v[1]-Ga[1]*v[0])/det;be=(ell[0]*Ga[1]-ell[1]*Ga[0])/det
    M=[[al*(i==j)+be*PL[i][j] for j in range(2)] for i in range(2)]
    return T,g,l,ell,PL,Ga,M
T_,g_,l_,ell,PL_,Ga_,M_=exact(Fr(1,2));
def Xq(p):
    S=[[Fr(0)]*8 for _ in range(6)];h=g_/l_
    for i in range(2):
        for j in range(2):
            d=Fr(i==j);m=M_[i][j]
            S[i][j]=d;S[i][6+j]=p[0]*d;S[i][2+j]=-p[1]*g_*m
            S[2+i][2+j]=d+(p[2]+p[1])*h*m;S[2+i][4+j]=(1-p[2])*h*m;S[2+i][6+j]=-p[0]/l_*d
            S[4+i][4+j]=d+p[2]*h*m;S[4+i][2+j]=-p[2]*h*m
    return S
def Aq(p):
    S=Xq(p);A=[[Fr(0)]*8 for _ in range(8)]
    for i in range(4):
        for r in range(2):
            for c in range(2):A[2*i+r][2*i+c]+=PL_[r][c]
            if i<3:
                for c in range(8):A[2*i+r][c]+=ell[r]*S[2*i][c]
    return A
def mm(a,b):
    bt=list(zip(*b));return [[sum(x*y for x,y in zip(r,c) if x and y) for c in bt] for r in a]
def tr(a):return [list(r) for r in zip(*a)]
def pd(Mx):
    a=[r[:] for r in Mx];n=len(a);d=[]
    for k in range(n):
        if a[k][k]<=0:return None
        d.append(a[k][k])
        for i in range(k+1,n):
            f=a[i][k]/a[k][k]
            for j in range(k,n):a[i][j]-=f*a[k][j]
    return d
simple=[[Fr(73,100),Fr(34,25)],[Fr(59,200),Fr(109,200)],[Fr(173,100),Fr(59,25)]]
V=list(itertools.product(*simple))
LEAN=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','AdaptiveData.lean')
