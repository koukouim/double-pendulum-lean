"""第 5 回の記事の図を描く。OUT に出力先を指定する"""
import pickle,warnings;warnings.filterwarnings('ignore')
from relearn_demo import *
import matplotlib;matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch,Rectangle
from matplotlib.animation import FuncAnimation,PillowWriter
plt.rcParams.update({'font.family':'Noto Sans CJK JP','axes.unicode_minus':False,'mathtext.fontset':'dejavuserif'})
BL,OR,GR,INK,SUB='#247de0','#f57431','#0f9d7a','#1f2328','#5f666d'
OUT=os.environ.get('OUT','figs')+'/';os.makedirs(OUT,exist_ok=True);PO=np.array(json.load(open('hjb.json'))['P'],float)/1000
def clean(ax):
  for s in ax.spines:ax.spines[s].set_visible(s=='bottom');ax.spines[s].set_color('#c9ced4')
  ax.tick_params(colors=SUB,length=3,labelsize=10);ax.grid(axis='y',color='#eceff2',lw=.8);ax.set_axisbelow(True)
def save(fig,n):fig.savefig(OUT+n,dpi=150,bbox_inches='tight',pad_inches=.12,facecolor='white');plt.close(fig);print(n,flush=True)
def data():
  f='/tmp/relearn_story.pkl'
  if os.path.exists(f):return pickle.load(open(f,'rb'))
  rng=np.random.default_rng(1);b=attempt(NOM5,start(rng),NOM5,rng);r=dict(before=b,story=story(AFTER,1));pickle.dump(r,open(f,'wb'));return r
D=data();FA,WIN=D['story'][0],D['story'][-1]
def pend(ax,W):
  ax.set_xlim(-W,W);ax.set_ylim(-1.2,1.25);ax.set_aspect('equal');ax.axis('off');ax.plot([-1.15,1.15],[-.09,-.09],color='#9aa1a8',lw=1);[ax.plot([s,s],[-.09,.12],color='#9aa1a8',lw=2) for s in(-1.15,1.15)]
  c=Rectangle((0,0),.3,.1,color='#404048',zorder=2);ax.add_patch(c);l=[ax.plot([],[],color=q,lw=4,solid_capstyle='round',zorder=3)[0] for q in(BL,OR)];m=[ax.plot([],[],'o',color=q,ms=9,zorder=4)[0] for q in(BL,OR)]
  def up(p,a,b):
    c.set_xy((p-.15,-.05));x1,y1=p+.5*np.sin(a),.5*np.cos(a);x2,y2=x1+.5*np.sin(b),y1+.5*np.cos(b);l[0].set_data([p,x1],[0,y1]);l[1].set_data([x1,x2],[y1,y2]);m[0].set_data([x1],[y1]);m[1].set_data([x2],[y2])
  return up
def fig01():
  Hs=[D['before']['H'],FA['H'],WIN['H']];fig,axs=plt.subplots(1,3,figsize=(9.6,4.0),dpi=100);fig.subplots_adjust(0,0,1,.84,.02);up=[pend(a,1.45) for a in axs];L=len(Hs[1])
  for q,t,s in((.012,'第 4 回の振子','抵抗なし'),(.347,'抵抗が加わったあと','同じ制御則'),(.682,'学び直したあと','1 回の失敗から作り直した')):fig.text(q,.935,t,fontsize=13,fontweight='bold',color=INK);fig.text(q,.88,s,fontsize=9.5,color=SUB)
  tx=fig.text(.945,.945,'',fontsize=10,color=SUB);m=axs[1].text(0,.95,'',ha='center',fontsize=14,fontweight='bold',color=INK);fr=list(range(0,300,3))+[299]*14
  def f_(i):
    k=fr[i];[u(*h[min(k,len(h)-1),1:4]) for u,h in zip(up,Hs)];tx.set_text(f'{k*.02:.1f} 秒');m.set_text('台車が端に達した' if k>=L-1 else '')
  FuncAnimation(fig,f_,len(fr)).save(OUT+'fig01.gif',PillowWriter(fps=16));f_(len(fr)-1);fig.savefig('/tmp/r1.png');f_(40);fig.savefig('/tmp/r1b.png');plt.close(fig);print('fig01 失敗',(L-1)*.02)
def gain(phi):
  c=Ctl(phi);k=np.zeros(6)
  for i in range(6):e=np.zeros(6);e[i]=1e-4;c.w=np.zeros((12,c.M+1));k[i]=np.array(FG(e,c.phi)[1]).ravel()@c.V(e)[1]/2e-4
  return k
def fig03():
  J=ca.Function('J',[x,ph],[ca.jacobian(f0,x),gx]);c=np.linspace(0,.07,141);fig,ax=plt.subplots(figsize=(8.2,3.6));clean(ax);ax.axvspan(.04,.06,color=GR,alpha=.12,lw=0)
  for k,co,l,dy in((gain(NOM5),OR,'第 4 回の制御則',0),(gain(AFTER),BL,'作り直した制御則',0)):
    r=[]
    for v in c:A,B=[np.array(m) for m in J(np.zeros(6),[1,.4,.5,v,v])];r.append(np.linalg.eigvals(A-B@k[None]).real.max())
    ax.plot(c,r,color=co,lw=2);ax.text(.0708,r[-1]+dy,l,fontsize=11,va='center',color=INK);i=np.where(np.diff(np.sign(r)))[0];print(l,'符号が変わる',c[i])
  ax.plot([0,.07],[0,0],color=INK,lw=1,ls=(0,(4,3)));ax.text(.0005,.14,'0 より上：直立から離れていく',fontsize=10.5,color=INK);ax.text(.05,3.05,'保証の対象\n0.04〜0.06',ha='center',fontsize=10.5,color=INK,va='top');ax.set_ylim(-2,3.2);ax.set_xlim(0,.089);ax.set_xticks([0,.02,.04,.06]);ax.set_xlabel('ヒンジの抵抗 $c_1=c_2$（N·m·s/rad）',color=SUB);ax.set_ylabel('離れる速さ（1/秒）',color=SUB);save(fig,'fig03.png')
def fig02():
  fig,ax=plt.subplots(figsize=(8.2,3.6));clean(ax)
  for o,co in((D['before'],BL),(FA,OR)):
    h=o['H'];v=h[:,8];t=h[:,0];k=np.isfinite(v);ax.plot(t[k],v[k],color=co,lw=2);print('V の増え最大',np.diff(v[k]).max(),'最大',np.nanmax(v),'最小',np.nanmin(v[t<3.3]))
  ax.set_xlim(0,5);ax.set_ylim(0,280);ax.set_xlabel('時間（秒）',color=SUB);ax.set_ylabel('第 4 回の地図で測った $V$',color=SUB);ax.text(3.0,40,'抵抗なし：減り続ける',fontsize=11,color=INK);i=FA['H'];ax.text(2.8,190,'抵抗 0.05：減らなくなり、\nやがて増える',fontsize=11,color=INK,ha='right');save(fig,'fig02.png')
def fig04():
  H=WIN['H'];n=round(6/DT);t=H[:n,0];U=H[:n,7];w=np.r_[0,np.cumsum(U[:-1]*np.diff(H[:n,1]))]
  A=H[:n,5];B=H[:n,6];d=.05*A**2+.05*(A-B)**2;Dd=np.r_[0,np.cumsum((d[1:]+d[:-1])/2)*DT]
  fig,ax=plt.subplots(figsize=(8.2,3.7));clean(ax);ax.plot(t,w,color=BL,lw=2);ax.plot(t,Dd,color=OR,lw=2);ax.axhline(5.88,color=SUB,lw=1,ls=(0,(4,3)));ax.text(.05,6.1,'抵抗がないときの仕事：5.88 J',fontsize=10.5,color=INK)
  ax.text(5.95,w[-1]+.3,f'力がした仕事 {w[-1]:.1f} J',ha='right',fontsize=11,color=INK);ax.text(5.95,Dd[-1]-1.2,f'抵抗に奪われた分 {Dd[-1]:.1f} J',ha='right',fontsize=11,color=INK);ax.set_xlim(0,6);ax.set_xlabel('時間（秒）',color=SUB);ax.set_ylabel('J',color=SUB);save(fig,'fig04.png');print('W',w[-1],'D',Dd[-1],'W-D',w[-1]-Dd[-1])
def region2(rows):
  A,b=norm(rows);P=[(np.cos(q),np.sin(q),bound(A,b,np.array([0,0,0,np.cos(q),np.sin(q)]))) for q in np.linspace(0,2*np.pi,48,endpoint=False)]
  return np.array([np.linalg.solve([P[i][:2],P[(i+1)%48][:2]],[P[i][2],P[(i+1)%48][2]]) for i in range(48)])
def fig05():
  r1=candidates(FA['Y'],FA['U']);k=round(WIN['sure']/DT);r2=candidates(WIN['Y'][:k+1],WIN['U'][:k]);fig,ax=plt.subplots(figsize=(5.6,5.2));ax.add_patch(Rectangle((.04,.04),.02,.02,fc=GR,alpha=.13,lw=0));ax.text(.0403,.0596,'保証の対象',fontsize=10.5,color=INK,va='top')
  for rows,co,al in(([r1],'#b5d3f5',1),([r1,r2],BL,.75)):q=region2(rows);ax.fill(*q.T,color=co,alpha=al,lw=0);print(q.min(0),q.max(0))
  ax.plot(.05,.05,'o',ms=9,color='white',mec=INK,mew=1.5);ax.annotate('本当の値',(.05,.05),(.0555,.0445),fontsize=10.5,color=INK,arrowprops=dict(arrowstyle='-',color=SUB,lw=1));e=WIN['phi'];ax.plot(e[3],e[4],'D',ms=7,color=OR,mec='white',mew=1);ax.annotate('推定値',(e[3],e[4]),(.0535,.0572),fontsize=10.5,color=INK,arrowprops=dict(arrowstyle='-',color=SUB,lw=1));ax.set_xlim(.037,.063);ax.set_ylim(.037,.063);ax.set_aspect('equal');ax.set_xticks([.04,.05,.06]);ax.set_yticks([.04,.05,.06]);ax.tick_params(colors=SUB,length=3)
  for s in ax.spines.values():s.set_color('#c9ced4')
  ax.set_xlabel('下のヒンジの抵抗 $c_1$',color=SUB);ax.set_ylabel('上のヒンジの抵抗 $c_2$',color=SUB);save(fig,'fig05.png')
def fig06():
  a=np.linspace(-5,5,401);A,B=np.meshgrid(np.radians(a),np.radians(a));f=lambda P:P[1,1]*np.sin(A)**2+2*P[1,2]*np.sin(A)*np.sin(B)+P[2,2]*np.sin(B)**2
  fig,ax=plt.subplots(figsize=(5.6,5.2));ax.contourf(a,a,f(PN),levels=[0,6],colors=[GR],alpha=.8);ax.contour(a,a,f(PO),levels=[9],colors=[OR],linewidths=1.8,linestyles='--');ax.plot([1.5,-1.5],[1.5,-1.5],'o',color='white',mec=INK,ms=6);ax.annotate('同じ角度に 1.5°',(1.5,1.5),(2.2,-.6),fontsize=10.5,color=INK,arrowprops=dict(arrowstyle='-',color=SUB,lw=1));ax.text(-4.8,4.7,'緑：新しい検査の範囲\n橙の破線：第 4 回の範囲\n（抵抗がないときだけ有効）',fontsize=10.5,color=INK,va='top')
  ax.set_aspect('equal');ax.tick_params(colors=SUB,length=3);ax.set_xlabel('下の振子の角度（度）',color=SUB);ax.set_ylabel('上の振子の角度（度）',color=SUB)
  for s in ax.spines.values():s.set_color('#c9ced4')
  save(fig,'fig06.png')
def fig07():
  fig,ax=plt.subplots(figsize=(9.6,3.9));ax.set_xlim(0,100);ax.set_ylim(0,41);ax.axis('off');O=('#ffe6cc','#d79b00');Bc=('#dae8fc','#6c8ebf');G=('#d5e8d4','#82b366')
  def box(x_,y,w,h,ti,s,fc,ec):ax.add_patch(FancyBboxPatch((x_,y),w,h,boxstyle='round,pad=0,rounding_size=.8',fc=fc,ec=ec,lw=1.4));ax.text(x_+w/2,y+h*.76,ti,ha='center',va='center',fontsize=13,fontweight='bold',color=INK);ax.text(x_+w/2,y+h*.54,s,ha='center',va='top',fontsize=10.2,color=INK,linespacing=1.5)
  def arr(p,l=None,at=None):
    q=np.array(p,float)
    if len(q)>2:ax.plot(*q[:-1].T,color='#333',lw=1.4)
    ax.annotate('',q[-1],q[-2],arrowprops=dict(arrowstyle='-|>',color='#333',lw=1.4,shrinkA=0,shrinkB=0))
    if l:ax.text(*at,l,fontsize=10.5,ha='center',va='center',color=INK,bbox=dict(fc='white',ec='none',pad=1.5))
  box(0,23,21,14,'動かす','HJB から作った制御則\n失敗してもよい',*O);box(28,23,25,14,'条件を満たすか','候補を絞れた・検査に通る\n$V_n<6$ の範囲に入った',*Bc);box(63,23,37,14,'保証のある状態','同じ制御則のまま、直立に近づく\n（定理 7。条件の一部は数値で確認）',*G);box(14,1,40,13,'学び直す','ありえない候補を消し、値を推定し直して\n同じ HJB から制御則を作り直す',*O)
  arr([(21,30),(28,30)]);arr([(53,30),(63,30)],'はい',(57.7,32.6));arr([(40.5,23),(40.5,14)],'いいえ・失敗',(40.5,18.5));arr([(14,7.5),(7,7.5),(7,23)]);save(fig,'fig07.png')
if __name__=='__main__':
  for k in(sys.argv[1:] or [f'fig0{i}' for i in range(1,8)]):globals()[k]()
