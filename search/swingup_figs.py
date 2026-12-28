"""第 4 回の記事の図を描く。先に swingup.py を実行する。OUT に出力先を指定する"""
import os
from swingup import *
import matplotlib;matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch,Circle,Rectangle,Polygon
from matplotlib.animation import FuncAnimation,PillowWriter
plt.rcParams.update({'font.family':'Noto Sans CJK JP','axes.unicode_minus':False,'mathtext.fontset':'dejavuserif'})
BL,OR,GR,GY,INK,SUB='#247de0','#f57431','#0f9d7a','#b8c4d0','#1f2328','#5f666d'
OUT=os.environ.get('OUT','figs')+'/';os.makedirs(OUT,exist_ok=True)
D=np.load('swingup.npz');X,U,Ks,K=[D[k+'2'] for k in('X','U','Ks','K')];P0=lambda B:[np.full(B,v) for v in NOM(2)]
def clean(ax):
  for s in ax.spines:ax.spines[s].set_visible(s=='bottom');ax.spines[s].set_color('#c9ced4')
  ax.tick_params(colors=SUB,length=3,labelsize=10);ax.grid(axis='y',color='#eceff2',lw=.8);ax.set_axisbelow(True)
def save(fig,n):fig.savefig(OUT+n,dpi=150,bbox_inches='tight',pad_inches=.12,facecolor='white');plt.close(fig);print(n,flush=True)
def lqr_only(x0,T=6.):
  x=x0;H=[x[:,0].copy()]
  for k in range(round(T/.002)):
    x=step(x,lambda y:np.clip(-KI@y,-20,20),P0(1),2,.002);H.append(x[:,0].copy())
  return np.array(H)[::10]
def nominal():
  x0=np.zeros((6,1));x0[1:3]=np.pi+np.radians(3);r=run(2,X,U,Ks,K,x0,P0(1),20,switch=True,T=7.,rec=True);return r,np.radians(3)
def pend(ax,w):
  ax.set_xlim(-w,w);ax.set_ylim(-1.18,1.18);ax.set_aspect('equal');ax.axis('off');ax.plot([-w,w],[-.09,-.09],color='#9aa1a8',lw=1)
  c=Rectangle((0,0),.3,.1,color='#404048',zorder=2);ax.add_patch(c);l=[ax.plot([],[],color=q,lw=4,solid_capstyle='round',zorder=3)[0] for q in(BL,OR)];m=[ax.plot([],[],'o',color=q,ms=10,zorder=4)[0] for q in(BL,OR)]
  def up(q,a,b):
    c.set_xy((q-.15,-.05));x1,y1=q+.5*np.sin(a),.5*np.cos(a);x2,y2=x1+.5*np.sin(b),y1+.5*np.cos(b)
    l[0].set_data([q,x1],[0,y1]);l[1].set_data([x1,x2],[y1,y2]);m[0].set_data([x1],[y1]);m[1].set_data([x2],[y2])
  return up
def fig01():
  r,d=nominal();H=r['H'][::10,:,0];ts=r['ts'][0];x0=np.zeros((6,1));x0[1:3]=np.pi+d;Lq=lqr_only(x0,7.);W1=1.75
  out=np.argmax(np.abs(Lq[:,0])>W1-.15) or len(Lq);fig,axs=plt.subplots(1,2,figsize=(7.6,4.3),dpi=100);fig.subplots_adjust(0,0,1,.86,.02);up=[pend(a,W1) for a in axs]
  for q,t,s in((.02,'LQR だけ','第 1 回の制御器をそのまま使う'),(.52,'振り上げてから LQR','範囲に入ったことを確かめて切り替える')):fig.text(q,.935,t,fontsize=13,fontweight='bold',color=INK);fig.text(q,.885,s,fontsize=9.5,color=SUB)
  tx=fig.text(.92,.945,'',fontsize=10,color=SUB);a1=axs[0].text(0,.75,'',ha='center',fontsize=14,fontweight='bold',color=INK);a2=axs[1].text(0,1.08,'',ha='center',fontsize=11,color=SUB)
  axs[1].plot([-1,-1],[-.14,-.04],color=SUB,lw=1);axs[1].plot([1,1],[-.14,-.04],color=SUB,lw=1);axs[1].text(1,-.2,'1 m',ha='center',va='top',fontsize=8.5,color=SUB)
  fr=list(range(0,min(len(H),300),3))+[299]*10
  def f_(i):
    k=fr[i];j=min(k,out);up[0](*Lq[j,:3]);up[1](*H[k,:3]);tx.set_text(f'{k*.02:.1f} 秒');a1.set_text('台車が走り去る' if k>=out else '');a2.set_text('LQR（証明した範囲の中）' if k*.02>=ts else '振り上げ中')
  FuncAnimation(fig,f_,len(fr)).save(OUT+'fig01.gif',PillowWriter(fps=16));f_(len(fr)//3);fig.savefig(OUT+'fig01_still.png');plt.close(fig);print('fig01 LQR leaves view at',out*.02,'switch',ts,'cart',r['cart'])
def box(ax,x,y,w,h,t,s,fc,ec):
  ax.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=0,rounding_size=.8',fc=fc,ec=ec,lw=1.4))
  ax.text(x+w/2,y+h*(.7 if s else .5),t,ha='center',va='center',fontsize=13,fontweight='bold',color=INK)
  if s:ax.text(x+w/2,y+h*.48,s,ha='center',va='top',fontsize=10.5,color=INK,linespacing=1.4)
def arr(ax,pts,lab=None,lp=None):
  for a,b in zip(pts[:-2],pts[1:-1]):ax.plot([a[0],b[0]],[a[1],b[1]],color='#333',lw=1.3)
  ax.annotate('',pts[-1],pts[-2],arrowprops=dict(arrowstyle='-|>',color='#333',lw=1.3,shrinkA=0,shrinkB=0))
  if lab:ax.text(*lp,lab,fontsize=10.5,ha='center',va='center',color=INK,bbox=dict(fc='white',ec='none',pad=1.5))
def fig02():
  fig,ax=plt.subplots(figsize=(9.6,3.5));ax.set_xlim(0,100);ax.set_ylim(0,36);ax.axis('off')
  box(ax,0,10,27,14,'振り上げ','最適制御でも、強化学習でも\n中身は問わない','#ffe6cc','#d79b00');box(ax,40,10,20,14,'検査','$W(\\mathbf{x}) < 1000$ か','#dae8fc','#6c8ebf');box(ax,75,10,25,14,'LQR','このあと倒れないことを\nLean で証明','#d5e8d4','#82b366')
  arr(ax,[(27,17),(40,17)]);arr(ax,[(60,17),(75,17)],'はい',(67,17));arr(ax,[(50,24),(50,31),(13.5,31),(13.5,24)],'いいえ：続ける',(32,31))
  ax.text(13.5,6.5,'シミュレーションで確認',ha='center',fontsize=10.5,color=SUB);ax.text(87.5,6.5,'証明で保証',ha='center',fontsize=10.5,color=SUB);save(fig,'fig02.png')
def en(x):
  c=np.cos;return .7*x[3]**2+x[4]**2/20+x[5]**2/40+c(x[1])/5*x[3]*x[4]+c(x[2])/10*x[3]*x[5]+c(x[1]-x[2])/20*x[4]*x[5]+1.96*c(x[1])+.98*c(x[2])
def fig03():
  x0=np.zeros((6,1));x0[1:3]=np.pi;r=run(2,X,U,Ks,K,x0,P0(1),20,switch=True,T=4.,rec=True);H=r['H'][:,:,0].T;t=np.arange(H.shape[1])*.002;E=en(H);u=r['U'][:,0];w=np.cumsum(u*H[3])*.002
  fig,ax=plt.subplots(figsize=(8.2,3.6));clean(ax);ax.plot(t,E,color=BL,lw=2);ax.axhline(2.94,color=SUB,lw=1,ls=(0,(4,3)));ax.axhline(-2.94,color=SUB,lw=1,ls=(0,(4,3)))
  ax.text(4,3.2,'静止して直立：+2.94 J',ha='right',fontsize=10.5,color=INK);ax.text(4,-2.75,'静止して垂れ下がり：−2.94 J',ha='right',va='bottom',fontsize=10.5,color=INK)
  ax.annotate('',(3.55,2.94),(3.55,-2.0),arrowprops=dict(arrowstyle='<-',color=INK,lw=1.2));ax.text(3.5,.4,'差は 5.88 J',ha='right',fontsize=12,fontweight='bold',color=INK)
  ax.set_xlabel('時間（秒）',color=SUB);ax.set_ylabel('力学的エネルギー（J）',color=SUB);ax.set_xlim(0,4);save(fig,'fig03.png');print('work check',w[-1],E[-1]-E[0],'Emax',E.max())
def fig04():
  r,d=nominal();H=r['H'][:,:,0].T;t=np.arange(H.shape[1])*.002;ts=r['ts'][0];n=2250
  fig,axs=plt.subplots(3,1,figsize=(8.2,6.2),sharex=True);fig.subplots_adjust(hspace=.32)
  for ax,ys,lab in zip(axs,([np.degrees(H[1]),np.degrees(H[2])],[H[0]],[r['U'][:,0]]),('角度（度）','台車の位置（m）','力（N）')):
    clean(ax)
    for y,c in zip(ys,(BL,OR)):ax.plot(t[:n],y[:n],color=c if len(ys)>1 else INK,lw=2)
    ax.axvspan(ts,t[n],color=GR,alpha=.10,lw=0);ax.set_title(lab,loc='left',fontsize=11,color=INK)
  axs[0].set_yticks([-180,0,180,360]);axs[0].text(ts+.05,axs[0].get_ylim()[1]*.93,'LQR に切り替え',fontsize=10.5,color=INK,va='top')
  k=int(1.0/.002);axs[0].legend(axs[0].lines[:2],['下の振子','上の振子'],frameon=False,fontsize=10,loc='lower left',ncol=2)
  for y in(-1,1):axs[1].axhline(y,color=SUB,lw=1,ls=(0,(4,3)))
  axs[2].set_xlabel('時間（秒）',color=SUB);axs[2].set_xlim(0,t[n]);save(fig,'fig04.png');print('u max',abs(r['U'][:,0]).max(),'after',r['u_after'])
def fig05():
  fig,axs=plt.subplots(1,2,figsize=(9,3.5));a=np.linspace(-.6,.6,400);A=.22
  for ax,y,lo,t in((axs[0],np.sinc(a/np.pi),1-A*A/6,'$\\sin a\\,/\\,a$'),(axs[1],np.cos(a),1-A*A/2,'$\\cos a$')):
    clean(ax);ax.add_patch(Rectangle((-A,lo),2*A,1-lo,fc=GR,alpha=.25,lw=0));ax.plot(a,y,color=BL,lw=2);ax.set_title(t,loc='left',fontsize=13,color=INK);ax.set_ylim(.8,1.02);ax.set_xlabel('下の振子の角度 $a$（rad）',color=SUB)
    ax.annotate(f'範囲の中では\n{lo:.4f} から 1 の間',(A*.6,lo),(.0,.87),ha='center',va='center',fontsize=10.5,color=INK,arrowprops=dict(arrowstyle='-',color=SUB,lw=1))
  save(fig,'fig05.png')
def fig06():
  g=np.arange(-34,34.01,.5);a,b=np.meshgrid(g,g);x=np.zeros((6,a.size));x[1],x[2]=np.radians(a.ravel()),np.radians(b.ravel());p=P0(a.size);dead=np.zeros(a.size,bool)
  for k in range(2000):
    x=step(x,lambda y:-KI@y,p,2,.004);bad=~np.isfinite(x).all(0)|(np.abs(x[1:3]).max(0)>2)|(np.abs(x).max(0)>100);dead|=bad;x[:,bad]=0
  ok=((~dead)&(np.abs(x).max(0)<.05)).reshape(a.shape);np.savez('region_map.npz',g=g,ok=ok)
  Q=PR[1:3,1:3];t=np.linspace(0,2*np.pi,400);Lc=np.linalg.cholesky(np.linalg.inv(Q/1000));e=np.degrees(Lc@np.array([np.cos(t),np.sin(t)]))
  fig,axs=plt.subplots(1,2,figsize=(9.4,4.7));fig.subplots_adjust(wspace=.25)
  for ax,L_ in zip(axs,(34,6.5)):
    ax.contourf(g,g,ok.astype(float),levels=[.5,1.5],colors=['#cfe2f8']);ax.fill(*e,color=GR,alpha=.85,lw=0);ax.set_xlim(-L_,L_);ax.set_ylim(-L_,L_);ax.set_aspect('equal')
    for s in ax.spines.values():s.set_color('#c9ced4')
    ax.tick_params(colors=SUB,length=3);ax.set_xlabel('下の振子の傾き（度）',color=SUB);ax.set_ylabel('上の振子の傾き（度）',color=SUB)
  axs[0].text(-32,31.5,'水色：シミュレーションで\n戻った範囲',fontsize=10.5,va='top',color=INK);axs[0].text(4,-31,'緑：必ず戻ると\n証明した範囲',fontsize=10.5,color=INK);axs[0].set_title('全体',loc='left',fontsize=12,color=INK);axs[1].set_title('中央を拡大',loc='left',fontsize=12,color=INK)
  axs[1].plot([5,-5],[5,-5],'o',color='white',mec=INK,ms=6);axs[1].annotate('同じ向きに 5°',(5,5),(1.0,5.7),fontsize=10.5,color=INK,ha='center')
  axs[1].add_patch(Rectangle((-1.5,-1.5),3,3,fc='none',ec=INK,lw=1.2));axs[1].annotate('どの向きでも 1.5°',(-1.5,1.5),(-3.6,3.4),fontsize=10.5,color=INK,ha='center',arrowprops=dict(arrowstyle='-',color=SUB,lw=1));save(fig,'fig06.png')
  dg=np.diag(ok);ad=np.diag(ok[::-1]);print('sim same-dir max',g[dg].max(),'opp max',g[ad].max(),'area ratio',np.pi*np.prod(np.linalg.svd(np.degrees(Lc))[1])/(ok.sum()*.25))
def fig07():
  rng=np.random.default_rng(3);r=run(2,X,U,Ks,K,hang(2,40,10,rng),P0(40),20,switch=True,T=6.,rec=True);H=r['H'];w=np.array([W(h) for h in H]);t=np.arange(len(w))*.002
  fig,ax=plt.subplots(figsize=(8.2,3.8));clean(ax);ax.semilogy(t,w,color=BL,lw=.9,alpha=.45);ax.axhline(1000,color=INK,lw=1.2,ls=(0,(4,3)));ax.text(.05,600,'W = 1000（検査の線）',fontsize=10.5,color=INK,va='top')
  ax.axvspan(np.median(r['ts']),6,color=GR,alpha=.10,lw=0);ax.text(5.95,3e6,'LQR',ha='right',fontsize=11,color=INK);ax.set_ylim(1e-2,2e7);ax.set_xlim(0,6);ax.set_xlabel('時間（秒）',color=SUB);ax.set_ylabel('$W$（対数目盛り）',color=SUB);save(fig,'fig07.png')
  i=t>=np.nanmax(r['ts'])+.02;print('switch',r['ts'].min(),r['ts'].max(),'W monotone after',(np.diff(w[i],axis=0)<=1e-6).all())
def fig08():
  R=json.load(open('swingup.json'));e=[5,10,15,30,50];fig,ax=plt.subplots(figsize=(7.6,3.8));clean(ax)
  for k,c,l in(('n2',BL,'2 本'),('n3',OR,'3 本')):
    y=[R[k][f'param_{q}']['ok_cart1']/10 for q in e];ax.plot(range(5),y,'-o',color=c,lw=2,ms=8,mec='white',mew=1.5)
    for i,v in enumerate(y):ax.text(i,v+(5 if k=='n2' else -9),f'{v:.0f}',ha='center',fontsize=10,color=INK)
    ax.text(4.2,y[-1],l,va='center',fontsize=12,fontweight='bold',color=INK)
  ax.set_xticks(range(5),[f'±{q} %' for q in e]);ax.set_ylim(-12,112);ax.set_yticks([0,50,100]);ax.set_xlim(-.3,4.6);ax.set_xlabel('質量と力の誤差',color=SUB);ax.set_ylabel('立て続けられた割合（%）',color=SUB);save(fig,'fig08.png')
if __name__=='__main__':
  import sys
  for k in(sys.argv[1:] or [f'fig0{i}' for i in range(1,9)]):globals()[k]()
