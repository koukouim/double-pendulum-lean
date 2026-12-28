"""記事 2（オブザーバ編）の数値：雑音の中でのゲインの比較、センサ構成の比較、サンプリングの影響
python observer_checks.py [試行回数]"""
import os,re,sys,numpy as np
from scipy.linalg import solve_continuous_are as care,expm
from scipy.signal import place_poles
_d=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','Data.lean')).read()
A,B,C,K,L=[np.array([[eval(v.strip()) for v in r.split(',')] for r in re.search(r'def %s\s*:.*?:=\s*!!\[(.*?)\]'%n,_d,re.S).group(1).split(';')],float) for n in 'ABCKL']
B=B[:,0];K=K[0];g=9.8;m0,m1,m2,l=1.,.2,.2,.5
def F(x,u): # x: (6, n) をまとめて計算
    a,b,wa,wb=x[1],x[2],x[4],x[5];ca,cb,cd,sa,sb,sd=np.cos(a),np.cos(b),np.cos(a-b),np.sin(a),np.sin(b),np.sin(a-b);ms=m1+m2
    M=np.empty((x.shape[1],3,3));M[:,0,0]=m0+ms;M[:,0,1]=M[:,1,0]=l*ms*ca;M[:,0,2]=M[:,2,0]=l*m2*cb;M[:,1,1]=l*l*ms;M[:,1,2]=M[:,2,1]=l*l*m2*cd;M[:,2,2]=l*l*m2
    h=np.array([u+l*ms*wa**2*sa+l*m2*wb**2*sb,l*(g*ms*sa-l*m2*wb**2*sd),l*m2*(g*sb+l*wa**2*sd)]).T
    return np.vstack([x[3:],np.linalg.solve(M,h[...,None])[...,0].T])
def rk(x,u,h):k1=F(x,u);k2=F(x+h/2*k1,u);k3=F(x+h/2*k2,u);k4=F(x+h*k3,u);return x+h/6*(k1+2*k2+2*k3+k4)
def noise_runs(n,T=20.,dt=1e-3,sig=.01,proc=10**-2.5):
    gains={'遅い極':place_poles(A.T,C.T,-np.linspace(1.5,2,6)).gain_matrix.T,'カルマン':L,'速い極':place_poles(A.T,C.T,-np.linspace(30,40,6)).gain_matrix.T}
    G=np.stack(list(gains.values()));k=len(G);x=np.zeros((6,k*n));x[1]=x[2]=np.radians(1);h=np.zeros_like(x);rng=np.random.default_rng(0)
    N=int(T/dt);s=N//4;ac={q:0. for q in('ee','uu','u1','du','th')};mx=np.zeros(k*n);up=None
    for i in range(N):
        v=np.tile(rng.standard_normal((3,n)),k)*sig;w=np.tile(rng.standard_normal((3,n)),k)*proc*np.sqrt(dt) # 3 つのゲインに同じ雑音
        y=x[:3]+v;u=-K@h;r=(y-h[:3]).reshape(3,k,n);h=h+dt*(A@h+B[:,None]*u+np.einsum('kij,jkn->ikn',G,r).reshape(6,-1))
        if i>=s:
            ac['ee']=ac['ee']+((x[1:3]-hp[1:3])**2).mean(0);ac['uu']=ac['uu']+u**2;ac['u1']=ac['u1']+u;ac['th']=ac['th']+(x[1:3]**2).mean(0);ac['du']=ac['du']+(u-up)**2;mx=np.maximum(mx,abs(u))
        up=u;x=rk(x,u,dt);x[3:]+=w;hp=h
    m=N-s;f=lambda q:q.reshape(k,n)
    return list(gains),{'推定誤差RMS[deg]':np.degrees(np.sqrt(f(ac['ee'])/m)),'入力の標準偏差[N]':np.sqrt(f(ac['uu'])/m-(f(ac['u1'])/m)**2),'入力の最大[N]':f(mx),'1msごとの入力変化RMS[N]':np.sqrt(f(ac['du'])/m),'揺れRMS[deg]':np.degrees(np.sqrt(f(ac['th'])/m))},f(abs(x[1:3]).max(0))
def sensors():
    W=np.zeros((6,6));W[3:,3:]=np.eye(3)*(10**-2.5)**2
    for nm,c in(('台車の位置だけ',C[:1]),('位置と 2 つの角度',C)):
        R=np.eye(len(c))*.01**2*1e-3;s=1e3
        S=care(A.T,c.T*1.,W*s**2,R*s**2)/s**2;O=np.vstack([c@np.linalg.matrix_power(A,j) for j in range(6)])
        print(nm,'推定誤差の標準偏差: 角度 %.3f, %.3f deg / 角速度 %.2f, %.2f deg/s'%tuple(np.degrees(np.sqrt(np.diag(S)[[1,2,4,5]]))),'可観測性行列の条件数 %.0f'%np.linalg.cond(O))
def sampled(dt): # 振子は連続時間、制御器とオブザーバ（前進オイラー）は dt ごと
    E=expm(np.block([[A,B[:,None]],[np.zeros((1,7))]])*dt);Ad,Bd=E[:6,:6],E[:6,6:]
    return abs(np.linalg.eigvals(np.block([[Ad,-Bd@K[None]],[dt*L@C,np.eye(6)+dt*(A-B[:,None]@K[None]-L@C)]]))).max()
if __name__=='__main__':
    sensors()
    print('最大の |固有値|: 1 ms %.6f'%sampled(1e-3),'安定な周期の上限 %.1f ms'%(max(d for d in np.arange(.5,100,.1) if all(sampled(q*1e-3)<1 for q in np.arange(.5,d+.01,.5)) and sampled(d*1e-3)<1)))
    n=int(sys.argv[1]) if len(sys.argv)>1 else 200;nm,r,last=noise_runs(n);print('試行',n,'転倒',(last>1).sum())
    for q,v in r.items():print(q,' / '.join('%s %.3f ± %.3f（試行ごとの標準偏差 %.3f）'%(a,b.mean(),1.96*b.std(ddof=1)/np.sqrt(n),b.std(ddof=1)) for a,b in zip(nm,v)))
    e=r['推定誤差RMS[deg]'];print('カルマンの推定誤差が 3 つの中で最小だった試行',(e.argmin(0)==1).sum(),'/',n)
    if len(sys.argv)>2: # 記事の図 8 を描く
        import matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
        plt.rcParams['font.family']='Noto Sans CJK JP';fig,ax=plt.subplots(1,3,figsize=(9.2,2.9),dpi=200)
        for a,q,t in zip(ax,('推定誤差RMS[deg]','入力の標準偏差[N]','揺れRMS[deg]'),('角度の推定誤差（度）','入力のばらつき（N）','振子の揺れ（度）')):
            v=r[q].mean(1);s=r[q].std(1,ddof=1);a.bar(nm,v,.62,color=('#b8c4d0','#247de0','#f57431'),yerr=s,error_kw=dict(ecolor='#3a4048',lw=1.1,capsize=4))
            for i in range(3):a.text(i,v[i]+s[i]+max(v+s)*.03,'%.2f'%v[i],ha='center',fontsize=11)
            a.set_ylim(0,max(v+s)*1.15);a.set_yticks([]);a.set_title(t,fontsize=11.5,pad=8);a.tick_params(axis='x',length=0,labelsize=11)
            for z in('top','left','right'):a.spines[z].set_visible(False)
            a.spines['bottom'].set_color('#c0c0c0')
        fig.tight_layout(w_pad=2);fig.savefig(sys.argv[2])
