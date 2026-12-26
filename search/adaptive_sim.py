"""前回と今回の制御器の比較、同定、でたらめな学習器のシミュレーション"""
from adaptive_mpc import *
from adaptive_mpc import _X,_A
_d=open(os.path.join(os.path.dirname(LEAN),'Data.lean')).read()
A,B,C,K0,L0=[np.array([[eval(v.strip()) for v in r.split(',')] for r in re.search(r'def %s\s*:.*?:=\s*!!\[(.*?)\]'%n,_d,re.S).group(1).split(';')],float) for n in 'ABCKL']
g_=9.8;L_=.5
def ratios(ph):r,M,m1,m2=ph;return np.array([r/M,(m1+m2)/M,(m1+m2)/m1])
def nl(x,u,ph): # full nonlinear model, x=(q,th1,th2,dq,w1,w2)
    r,M,m1,m2=ph;_,a,b,_,w1,w2=x;ca,cb,cd,sd=np.cos(a),np.cos(b),np.cos(a-b),np.sin(a-b);ms=m1+m2
    MM=np.array([[M+ms,ms*L_*ca,m2*L_*cb],[ms*L_*ca,ms*L_**2,m2*L_*L_*cd],[m2*L_*cb,m2*L_*L_*cd,m2*L_**2]])
    h=np.array([ms*L_*np.sin(a)*w1**2+m2*L_*np.sin(b)*w2**2+r*u,ms*g_*L_*np.sin(a)-m2*L_*L_*sd*w2**2,m2*g_*L_*np.sin(b)+m2*L_*L_*sd*w1**2])
    return np.r_[x[3:],np.linalg.solve(MM,h)]
def rk(f,x,h):k1=f(x);k2=f(x+h/2*k1);k3=f(x+h/2*k2);k4=f(x+h*k3);return x+h/6*(k1+2*k2+2*k3+k4)
def old(ph,deg,T,h=.002):
    s=np.zeros(12);s[1]=s[2]=np.radians(deg);out=[s[:6].copy()]
    s[6:9]=s[:3]  # give the old observer the measured angles too
    f=lambda s:np.r_[nl(s[:6],-(K0@s[6:])[0],ph),A@s[6:]-B[:,0]*(K0@s[6:])[0]+L0@(s[:3]-s[6:9])]
    for i in range(int(round(T/h))):
        s=rk(f,s,h) if abs(s[1:3]).max()<1.5 else s
        if (i+1)%10==0:out.append(s[:6].copy())
    return np.array(out)
def new(ph,deg,T):
    x=np.zeros(6);x[1]=x[2]=np.radians(deg);z=z_init(np.array([0,0,x[1],0,x[2],0]));out=[x.copy()];us=[]
    for k in range(int(round(T/.02))):
        u=K@z;y=x[:3].copy();us.append(u);z=np.concatenate([PL@z[2*i:2*i+2]+ell*y[i] for i in range(3)]+[PL@z[6:]+Ga*u])
        for _ in range(10):x=rk(lambda s:nl(s,u,ph),x,.002)
        out.append(x.copy())
    return np.array(out),np.array(us)
def ident_step(box,x,z,et):
    y=x[[0,2,4]];c0=(_X((0,0,0))@z)[[0,2,4]];J=np.array([(_X(e)@z)[[0,2,4]]-c0 for e in np.eye(3)]).T;box=box.copy()
    for _ in range(4):
        for i in range(3):
            for j in range(3):
                if abs(J[i,j])<1e-12:continue
                o=[m for m in range(3) if m!=j];mid=sum(J[i,m]*box[m].mean() for m in o);r=sum(abs(J[i,m])*(box[m,1]-box[m,0])/2 for m in o)+et[i]+1e-13
                v=(y[i]-c0[i]-mid)/J[i,j];w=r/abs(J[i,j]);box[j]=[max(box[j,0],v-w),min(box[j,1],v+w)]
    return box
def check(z,c,box,a,b,k0,cache={}):
    """numeric version of `Valid` for a correction sequence c followed by the certified controller"""
    N=len(c);pc=box.mean(1);dl=(box[:,1]-box[:,0])/2;Fc=_A(pc)+np.outer(G,K);gens=[];Q=np.abs(H.T@Pf@H)
    for j in range(N):
        rad=lambda v:sum(abs(v@q) for q in gens)
        if abs(K@z+c[j])+rad(K)>um:return False
        for v,bd in rowsX:
            if abs(v@z)+rad(v)>bd:return False
        add=[]
        for i in range(3):
            d=_dA[i];U,sv,Vt=_svd[i];al=dl[i]*(abs(Vt[0]@z)+rad(Vt[0]));add.append(U[:,0]*sv[0]*al)
        e=eta(a,b,k0+j);add+=[H[:,i]*e[i] for i in range(3)]
        gens=[Fc@q for q in gens]+add;z=Fc@z+G*c[j]
    tail=sum(math.sqrt(eta(a,b,k0+N+i)@Q@eta(a,b,k0+N+i)) for i in range(40))
    return np.linalg.norm(Lc@z)+sum(np.linalg.norm(Lc@q) for q in gens)+tail<=math.sqrt(LV)
_dA=[_A(pn+e)-_A(pn) for e in np.eye(3)];_svd=[np.linalg.svd(d) for d in _dA]
def linear(ph,deg,steps,mode,amp=8.,N=6,seed=0,bias=0.):
    rng=np.random.default_rng(seed);p=tuple(ratios(ph));x=np.zeros(6);x[2]=x[4]=np.radians(deg);z=z_init(x);a,b=eps0(x,z,box0)
    box=box0.copy();boxes=[box];X_=[x];acc=0;pl=[];us=[]
    assert abs(x-_X(p)@z)[[0,2,4]].max()<=a.max()+1e-12
    for k in range(steps):
        if mode!='none':
            prop=bias+rng.uniform(-amp,amp,N)
            if mode=='raw':pl=list(prop)
            elif check(z,prop,box,a,b,k):pl=list(prop);acc+=1
        c=pl.pop(0) if pl else 0.
        u=K@z+c;us.append(u);box=ident_step(box,x,z,eta(a,b,min(k,399)));assert (box[:,0]-1e-7<=p).all() and (p<=box[:,1]+1e-7).all()
        z=np.concatenate([PL@z[2*i:2*i+2]+ell*x[2*i] for i in range(3)]+[PL@z[6:]+Ga*u]);x=plant(p,x,u);X_.append(x);boxes.append(box)
        if abs(x[2])>1.5 :break
    return np.array(X_),np.array(boxes),acc,np.array(us)
if __name__=='__main__':
    if '--corners' in sys.argv:
      for q in itertools.product((.85,1.15),repeat=4):
        ph=(q[0],q[1],.2*q[2],.2*q[3]);o=old(ph,2,6);n,us=new(ph,2,6)
        print(np.round(ph,3),'old max %.1f end %.2f | new max %.1f end %.3f peak u %.1f'%(np.degrees(abs(o[:,1:3]).max()),np.degrees(abs(o[-1,1:3]).max()),np.degrees(abs(n[:,1:3]).max()),np.degrees(abs(n[-1,1:3]).max()),abs(us).max()),flush=True)
    ph=(.9,1.1,.18,.215)
    for amp,bias in((8,0),(15,0),(10,5),(10,10),(5,10)):
      for md in('raw','sup'):
        X_,bx_,acc,us=linear(ph,1.,300,md,amp=amp,bias=bias);print(amp,bias,md,'steps',len(X_)-1,'max tilt %.2f cart %.2f peak u %.1f accepted %d'%(np.degrees(abs(X_[:,[2,4]]).max()),abs(X_[:,0]).max(),abs(us).max(),acc),flush=True)
    X_,bx_,_,_=linear(ph,1.,100,'none')
    for k in(0,5,10,15,20,30,50,100):print(k,((bx_[k][:,1]-bx_[k][:,0])/(box0[:,1]-box0[:,0])*100).round(1))
    # largest recoverable tilt of the new certified controller on the nonlinear model
    for nm,ph in(('nominal',(1,1,.2,.2)),):
        r=[d for d in range(1,30) if np.degrees(abs(new(ph,d,6)[0][-1,1:3]).max())<.5];print(nm,'recovers',r)
