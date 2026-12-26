"""記事の図を描く。OUT に出力先を指定する"""
from adaptive_sim import *
from adaptive_sim import _X,_A
import matplotlib;matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch,Circle,Rectangle
from matplotlib.animation import FuncAnimation,PillowWriter
from matplotlib import font_manager as fm
plt.rcParams['font.family']='Noto Sans CJK JP';plt.rcParams['axes.unicode_minus']=False;plt.rcParams['mathtext.fontset']='dejavuserif'
BL,OR,GR,GY='#247de0','#f57431','#0f9d7a','#b8c4d0';INK,SUB='#1f2328','#5f666d'
OUT=os.environ.get('OUT','figs')+'/'
import os;os.makedirs(OUT,exist_ok=True)
def clean(ax,keep=('bottom',)):
    for s in ax.spines:ax.spines[s].set_visible(s in keep);ax.spines[s].set_color('#c9ced4')
    ax.tick_params(colors=SUB,length=3)
def pend(ax,W=1.0):
    ax.set_xlim(-W,W);ax.set_ylim(-.28,1.25);ax.set_aspect('equal');ax.axis('off')
    ax.plot([-W,W],[-.09,-.09],color='#9aa1a8',lw=1)
    cart=Rectangle((0,0),.3,.1,color='#404048');ax.add_patch(cart)
    wh=[Circle((0,0),.025,color='#404048') for _ in range(2)];[ax.add_patch(w) for w in wh]
    l1,=ax.plot([],[],color=BL,lw=4,solid_capstyle='round',zorder=3);l2,=ax.plot([],[],color=OR,lw=4,solid_capstyle='round',zorder=3)
    m1,=ax.plot([],[],'o',color=BL,ms=11,zorder=4);m2,=ax.plot([],[],'o',color=OR,ms=11,zorder=4)
    def upd(q,a,b):
        cart.set_xy((q-.15,-.05));wh[0].center=(q-.09,-.065);wh[1].center=(q+.09,-.065)
        X1,Y1=q+.5*np.sin(a),.5*np.cos(a);X2,Y2=X1+.5*np.sin(b),Y1+.5*np.cos(b)
        l1.set_data([q,X1],[0,Y1]);l2.set_data([X1,X2],[Y1,Y2]);m1.set_data([X1],[Y1]);m2.set_data([X2],[Y2])
    return upd
def old_vs_new():
    ph=(.85,1.15,.17,.23);T=6;o=old(ph,2,T);n,_=new(ph,2,T);it=np.argmax(abs(o[:,1:3]).max(1)>np.radians(60)) or len(o)
    fig,axs=plt.subplots(1,2,figsize=(7.6,3.5),dpi=100);fig.subplots_adjust(0,.0,1,.84,.02)
    U=[pend(a,1.4) for a in axs]
    for q,t,s in zip((.02,.53),('前回の制御器','今回の制御器'),('公称値だけで設計','誤差の範囲全体で設計')):fig.text(q,.93,t,fontsize=13,fontweight='bold',color=INK);fig.text(q,.865,s,fontsize=9.5,color=SUB)
    tx=fig.text(.91,.93,'',fontsize=10,color=SUB);fl=axs[0].text(0,.98,'',fontsize=14,color=INK,ha='center',fontweight='bold')
    fr=list(range(0,len(n),3))+[len(n)-1]*10
    def up(i):
        k=fr[i];ko=min(k,it);U[0](o[ko,0],o[ko,1],o[ko,2]);U[1](n[k,0],n[k,1],n[k,2]);tx.set_text(f'{k*.02:.1f} 秒');fl.set_text('倒れた' if k>=it else '')
    FuncAnimation(fig,up,len(fr)).save(OUT+'fig01.gif',PillowWriter(fps=16));plt.close(fig);print('old falls at',it*.02,'cart',abs(o[:it,0]).max(),abs(n[:,0]).max())
def box(ax,x,y,w,h,t,s,fc,ec):
    ax.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=0,rounding_size=.8',fc=fc,ec=ec,lw=1.4))
    n=s.count('\n')+1 if s else 0;top=y+h/2+(n*2.1)/1.0*.62
    ax.text(x+w/2,top if s else y+h/2,t,ha='center',va='center',fontsize=13,fontweight='bold',color=INK)
    if s:ax.text(x+w/2,top-2.4,s,ha='center',va='top',fontsize=10.5,color=INK,linespacing=1.45)
def arr(ax,pts,lab=None,lp=None,ha='center'):
    for a,b in zip(pts[:-2],pts[1:-1]):ax.plot([a[0],b[0]],[a[1],b[1]],color='#333',lw=1.3)
    ax.annotate('',pts[-1],pts[-2],arrowprops=dict(arrowstyle='-|>',color='#333',lw=1.3,shrinkA=0,shrinkB=0))
    if lab:ax.text(*lp,lab,fontsize=10.5,ha=ha,va='center',color=INK,bbox=dict(fc='white',ec='none',pad=1.5))
B_=('#dae8fc','#6c8ebf');O_=('#ffe6cc','#d79b00');G_=('#d5e8d4','#82b366');W_=('white','#666');P_=('#e1d5e7','#9673a6')
def ratios_diagram():
    fig,ax=plt.subplots(figsize=(9.6,4.0),dpi=150);ax.set_xlim(0,100);ax.set_ylim(0,41);ax.axis('off')
    names=[('モータの力','$\\rho$'),('台車の質量','$M$'),('下の振子の質量','$m_1$'),('上の振子の質量','$m_2$')]
    for i,(a,b) in enumerate(names):box(ax,0,31-i*9,28,7,f'{a}  {b}','',*O_)
    r=[('$p_1 = \\rho\\,/\\,M$','力の効き方',(0,1)),('$p_2 = (m_1+m_2)\\,/\\,M$','振子が台車を押す強さ',(1,2,3)),('$p_3 = (m_1+m_2)\\,/\\,m_1$','2 本の振子の引き合い',(2,3))]
    for j,(t,s,fr) in enumerate(r):
        y=28.5-j*12;box(ax,44,y,30,9,t,s,*B_)
        for i in fr:arr(ax,[(28,34.5-i*9),(44,y+4.5)])
        arr(ax,[(74,y+4.5),(84,20.5)])
    box(ax,84,14.5,16,12,'運動','同じ比なら\n同じ動き',*G_)
    ax.text(14,40,'未知の量：4 つ',ha='center',fontsize=11,color=SUB);ax.text(59,40,'運動に効く量：3 つの比',ha='center',fontsize=11,color=SUB)
    fig.savefig(OUT+'fig03.png',bbox_inches='tight',pad_inches=.1);plt.close(fig)
def old_unstable():
    rng=np.random.default_rng(1);es=(5,8,10,15,20);v=[]
    def AB(p):
        a=np.zeros((6,6));a[:3,3:]=np.eye(3);a[3,1]=-p[1]*g;a[4,1]=(p[2]+p[1])*g/l;a[4,2]=(1-p[2])*g/l;a[5,1]=-p[2]*g/l;a[5,2]=p[2]*g/l
        return a,p[0]*np.array([[0],[0],[0],[1],[-1/l],[0]])
    for e in es:
        bad=0
        for _ in range(4000):
            r,Mc,m1,m2=1+e/100*rng.uniform(-1,1,4);a,b=AB((r/Mc,.2*(m1+m2)/Mc,(m1+m2)/m1));bad+=np.linalg.eigvals(np.block([[a,-b@K0],[L0@C,A-B@K0-L0@C]])).real.max()>=0
        v.append(bad/40)
    print('unstable %',v)
    fig,ax=plt.subplots(figsize=(7.2,3.2),dpi=200);bs=ax.bar([f'±{e} %' for e in es],v,width=.55,color=OR)
    for b,x in zip(bs,v):ax.text(b.get_x()+b.get_width()/2,x+.4,f'{x:.1f} %' if 0<x<10 else f'{x:.0f} %',ha='center',fontsize=11,color=INK)
    clean(ax);ax.set_yticks([]);ax.set_ylim(0,22);ax.set_xlabel('モータの力と 3 つの質量の誤差（一様乱数 4000 組、線形モデル）',fontsize=10,color=SUB);ax.tick_params(axis='x',labelsize=11)
    ax.set_title('前回の制御器が不安定になる割合',fontsize=12,color=INK,loc='left');fig.tight_layout();fig.savefig(OUT+'fig02.png');plt.close(fig)
def structure():
    fig,ax=plt.subplots(figsize=(9.6,5.4),dpi=150);ax.set_xlim(0,100);ax.set_ylim(0,57);ax.axis('off')
    box(ax,2,42,25,13,'学習器','計画を提案する\n中身は何でもよい',*P_)
    box(ax,36,42,30,13,'監督器','検査に通れば採用\n通らなければ前の計画の続き',*G_)
    box(ax,74,42,24,13,'二重倒立振子','質量と力に誤差がある',*B_)
    box(ax,36,21,30,12,'証明済みの制御器','u = Kz ＋ 補正 c',*G_)
    box(ax,74,21,24,12,'フィルタ','状態 z を更新\n未知の値は使わない',*O_)
    box(ax,36,2,30,11,'同定','矛盾しない値の範囲 Θ',*O_)
    arr(ax,[(27,48.5),(36,48.5)],'提案',(31.5,51))
    arr(ax,[(51,42),(51,33)],'補正 c',(51,37.5))
    arr(ax,[(66,30),(70,30),(70,48.5),(74,48.5)],'力 u',(70,39.5))
    arr(ax,[(86,42),(86,33)],'位置と 2 つの角度',(86,37.5))
    arr(ax,[(74,24),(66,24)],'z',(71,24))
    arr(ax,[(86,21),(86,7.5),(66,7.5)],'測定値と z',(76,7.5))
    arr(ax,[(36,7.5),(31,7.5),(31,44.5),(36,44.5)],'範囲 Θ',(31,27))
    fig.savefig(OUT+'fig06.png',bbox_inches='tight',pad_inches=.1);plt.close(fig)
def identification():
    ph=(.9,1.1,.18,.215);p=ratios(ph);X_,bx_,_,_=linear(ph,1.,50,'none');t=np.arange(len(bx_))*.02
    fig,axs=plt.subplots(1,3,figsize=(9.6,3.1),dpi=150)
    for i,(a,n) in enumerate(zip(axs,('$p_1 = \\rho/M$','$p_2 = (m_1+m_2)/M$','$p_3 = (m_1+m_2)/m_1$'))):
        a.fill_between(t,bx_[:,i,0],bx_[:,i,1],step='post',color=BL,alpha=.28,lw=0);a.axhline(p[i],color=OR,lw=1.8);clean(a,('bottom','left'));a.set_title(n,fontsize=12,color=INK,loc='left');a.set_xlabel('時間（秒）',fontsize=10,color=SUB);a.margins(x=0)
        d=box0[i,1]-box0[i,0];a.set_ylim(box0[i,0]-.05*d,box0[i,1]+.05*d)
    axs[0].text(.3,1.22,'矛盾しない値の範囲',fontsize=10,color=INK);axs[0].annotate('',(.085,1.2),(.29,1.24),arrowprops=dict(arrowstyle='-',color=SUB,lw=.8));axs[0].text(.55,p[0]+.03,'本当の値',fontsize=10,color=INK)
    fig.tight_layout();fig.savefig(OUT+'fig04.png');plt.close(fig)
def vertices():
    fig=plt.figure(figsize=(6.4,4.6),dpi=170);ax=fig.add_subplot(projection='3d');b=box0
    c=list(itertools.product(*b))
    for i in range(8):
        for j in range(i):
            if sum(x!=y for x,y in zip(c[i],c[j]))==1:ax.plot(*zip(c[i],c[j]),color='#7f8a95',lw=1.3)
    r=np.random.default_rng(0);q=np.array([ratios((1+.15*u[0],1+.15*u[1],.2*(1+.15*u[2]),.2*(1+.15*u[3]))) for u in r.uniform(-1,1,(1200,4))])
    ax.scatter(*q.T,s=3,color=GY,alpha=.55,label='±15 % の誤差で実際に起きる値');ax.scatter(*zip(*c),s=62,color=OR,depthshade=False,label='Lean で検査した 8 つの頂点')
    for s,n in zip((ax.set_xlabel,ax.set_ylabel,ax.set_zlabel),('$p_1$','$p_2$','$p_3$')):s(n,fontsize=12)
    for a in(ax.xaxis,ax.yaxis,ax.zaxis):a.pane.fill=False;a.pane.set_edgecolor('#e3e6ea');a._axinfo['grid']['color']='#eceff2'
    ax.tick_params(labelsize=8,colors=SUB);ax.view_init(20,-58);ax.legend(loc='upper center',bbox_to_anchor=(.5,1.07),ncol=1,frameon=False,fontsize=10)
    ax.set_box_aspect((1,1,.85),zoom=.92);fig.savefig(OUT+'fig05.png');plt.close(fig)
def horizon():  # 各点は、その長さまでで最良の計画
    t=pickle.load(open('adaptive_table.pkl','rb'));Ns=(0,3,6,10,15,20);fig,ax=plt.subplots(figsize=(7.6,4.1),dpi=190)
    for f,c,n in((.1,BL,'範囲が 1 割まで狭まった後'),(.5,GR,'範囲が半分になった後'),(1.,OR,'同定する前')):
        v=list(np.maximum.accumulate([t[f,N] for N in Ns]));ax.plot([N*.02 for N in Ns],v,'o-',color=c,lw=2,ms=6.5,mec='white',mew=1.2,clip_on=False,zorder=3);ax.text(.408,v[-1],f'{n}\n{v[-1]:.1f}°',va='center',fontsize=10.5,color=INK)
    clean(ax,('bottom','left'));ax.grid(axis='y',color='#eceff2');ax.set_axisbelow(True);ax.set_xlim(0,.4);ax.set_ylim(0,7.2);ax.set_yticks(range(0,8,2),[f'{i}°' for i in range(0,8,2)]);ax.set_xticks([0,.06,.12,.2,.3,.4],['0','0.06','0.12','0.2','0.3','0.4'])
    ax.set_xlabel('先読みの長さの上限（秒）',fontsize=10.5,color=SUB);ax.set_title('安全な計画が見つかる最大の傾き',fontsize=12,color=INK,loc='left');fig.subplots_adjust(.08,.14,.72,.9);fig.savefig(OUT+'fig08.png');plt.close(fig)
def supervisor():
    ph=(.9,1.1,.18,.215);R=[linear(ph,1.,300,m,amp=10,bias=10) for m in('raw','sup')]
    fig=plt.figure(figsize=(7.6,4.5),dpi=100);U=[];ln=[]
    for i,(t,s) in enumerate((('検査なし','学習器の提案をそのまま使う'),('検査あり','通らない提案は捨て、前の計画を続ける'))):
        a=fig.add_axes([.02+.5*i,.36,.46,.46]);a.set_xlim(-.6,2.);a.set_ylim(-.25,1.15);a.set_aspect('equal');a.axis('off')
        up=pend(a);a.set_xlim(-1.75,1.75);a.set_ylim(-.28,1.15);a.plot([-1.75,1.75],[-.09,-.09],color='#9aa1a8',lw=1);a.plot([-1,-1],[-.2,.25],color=SUB,lw=1.2,ls='--');a.plot([1,1],[-.2,.25],color=SUB,lw=1.2,ls='--')
        a.text(1.02,.3,'+1 m',fontsize=8.5,color=SUB,ha='center');a.text(-1,.3,'−1 m',fontsize=8.5,color=SUB,ha='center')
        fig.text(.03+.5*i,.94,t,fontsize=13,fontweight='bold',color=INK);fig.text(.03+.5*i,.885,s,fontsize=9.5,color=SUB)
        b=fig.add_axes([.07+.5*i,.1,.39,.2]);clean(b,('bottom','left'));b.set_xlim(0,6);b.set_ylim(-1.8,1.8);b.set_yticks([-1,0,1],['−1','0','1']);b.axhspan(-1,1,color='#eef2f6',lw=0);b.set_title('台車の位置（m）と許容範囲',fontsize=9,color=SUB,loc='left');b.tick_params(labelsize=8);U.append(up);ln.append(b.plot([],[],color=GR,lw=1.8)[0])
    tx=fig.text(.9,.94,'',fontsize=10,color=SUB);fr=list(range(0,301,4))+[300]*10
    def upd(i):
        k=fr[i]
        for r,u,q in zip(R,U,ln):x=r[0];u(x[k,0],x[k,2],x[k,4]);q.set_data(np.arange(k+1)*.02,x[:k+1,0])
        tx.set_text(f'{k*.02:.1f} 秒')
    FuncAnimation(fig,upd,len(fr)).save(OUT+'fig07.gif',PillowWriter(fps=12));plt.close(fig)
    print('supervisor',[(abs(r[0][:,0]).max().round(2),abs(r[3]).max().round(1),r[2]) for r in R])
if __name__=='__main__':
    for f in(sys.argv[1:] or ['old_vs_new','ratios_diagram','old_unstable','structure','identification','vertices','horizon','supervisor']):globals()[f]()
