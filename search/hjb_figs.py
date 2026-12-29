"""第 4 回の記事の図を描く。OUT に出力先を指定する"""
import os
from hjb_char import *
import matplotlib;matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch,Rectangle
from matplotlib.animation import FuncAnimation,PillowWriter
# 図の数値は、しきい値のない 1 本の制御則のシミュレーション（ずれなし）
plt.rcParams.update({'font.family':'Noto Sans CJK JP','axes.unicode_minus':False,'mathtext.fontset':'dejavuserif'})
BL,OR,GR,INK,SUB='#247de0','#f57431','#0f9d7a','#1f2328','#5f666d'
OUT=os.environ.get('OUT','figs')+'/';os.makedirs(OUT,exist_ok=True)
def clean(ax):
  for s in ax.spines:ax.spines[s].set_visible(s=='bottom');ax.spines[s].set_color('#c9ced4')
  ax.tick_params(colors=SUB,length=3,labelsize=10);ax.grid(axis='y',color='#eceff2',lw=.8);ax.set_axisbelow(True)
def save(fig,n):fig.savefig(OUT+n,dpi=150,bbox_inches='tight',pad_inches=.12,facecolor='white');plt.close(fig);print(n,flush=True)
h=make();c=start();H,ok=simulate(c,X0,T=10.)
t,X,U,V=H[:,0],H[:,1:7],H[:,7],H[:,8];Vh=np.array([h.Vin(q) for q in X]);inside=Vh<C;tin=t[np.where(~inside)[0][-1]+1]
fv=np.isfinite(V);Vi=np.interp(t,t[fv],V[fv]);print('ok',ok,'V0',V[0],'V の最大の増え',np.diff(V[fv]).max(),'力',abs(U).max(),'台車',abs(X[:,0]).max(),'範囲に入る',tin,'コスト',sum(float(h.l(q,w)) for q,w in zip(X,U))*.002,'仕事',(U[:-1]*np.diff(X[:,0])).sum())
def fig01():
  s=np.arange(0,int(7/.002),25);fr=list(s)+[s[-1]]*12
  fig=plt.figure(figsize=(7.6,4.4),dpi=100);ax=fig.add_axes([.01,.02,.6,.84]);b=fig.add_axes([.70,.16,.27,.62]);W=1.25
  ax.set_xlim(-W,W);ax.set_ylim(-1.2,1.2);ax.set_aspect('equal');ax.axis('off');ax.plot([-W,W],[-.09,-.09],color='#9aa1a8',lw=1)
  c=Rectangle((0,0),.3,.1,color='#404048',zorder=2);ax.add_patch(c);l=[ax.plot([],[],color=q,lw=5,solid_capstyle='round',zorder=3)[0] for q in(BL,OR)];m=[ax.plot([],[],'o',color=q,ms=11,zorder=4)[0] for q in(BL,OR)]
  fig.text(.02,.93,'ぶら下がりから直立まで、制御則は 1 本',fontsize=14,fontweight='bold',color=INK);tx=fig.text(.97,.935,'',fontsize=11,color=SUB,ha='right')
  clean(b);b.set_xlim(0,7);b.set_ylim(0,140);b.set_title('残りのコスト $V$',loc='left',fontsize=11.5,color=INK);b.set_xlabel('時間（秒）',fontsize=10,color=SUB);ln,=b.plot([],[],color=GR,lw=2.2);dt,=b.plot([],[],'o',color=GR,ms=7)
  def up(i):
    k=fr[i];q,a,d=X[k,:3];c.set_xy((q-.15,-.05));x1,y1=q+.5*np.sin(a),.5*np.cos(a);x2,y2=x1+.5*np.sin(d),y1+.5*np.cos(d)
    l[0].set_data([q,x1],[0,y1]);l[1].set_data([x1,x2],[y1,y2]);m[0].set_data([x1],[y1]);m[1].set_data([x2],[y2]);tx.set_text(f'{t[k]:.1f} 秒');ln.set_data(t[:k+1:10],Vi[:k+1:10]);dt.set_data([t[k]],[Vi[k]])
  FuncAnimation(fig,up,len(fr)).save(OUT+'fig01.gif',PillowWriter(fps=20));up(70);fig.savefig('/tmp/fig01_still.png');plt.close(fig);print('fig01')
def box(ax,x,y,w,h_,ti,s,fc,ec):
  ax.add_patch(FancyBboxPatch((x,y),w,h_,boxstyle='round,pad=0,rounding_size=.8',fc=fc,ec=ec,lw=1.4));ax.text(x+w/2,y+h_*.76,ti,ha='center',va='center',fontsize=13,fontweight='bold',color=INK);ax.text(x+w/2,y+h_*.54,s,ha='center',va='top',fontsize=10.5,color=INK,linespacing=1.5)
def fig02():  # 最短経路の「残りの距離」
  G=['.....','.##..','...#.','.#...'];R_,C_=4,5;goal=(0,4);D={goal:0};q=[goal]
  while q:
    r,c=q.pop(0)
    for a,b in((r+1,c),(r-1,c),(r,c+1),(r,c-1)):
      if 0<=a<R_ and 0<=b<C_ and G[a][b]=='.' and (a,b) not in D:D[a,b]=D[r,c]+1;q.append((a,b))
  fig,ax=plt.subplots(figsize=(6.4,4.6));ax.set_xlim(-.05,5.05);ax.set_ylim(-.05,4.05);ax.set_aspect('equal');ax.axis('off');mx=max(D.values());cm=matplotlib.colors.LinearSegmentedColormap.from_list('g',['#0f9d7a','#e8f5f1'])
  for r in range(R_):
    for c in range(C_):
      y=R_-1-r;w=G[r][c]=='#';ax.add_patch(Rectangle((c+.03,y+.03),.94,.94,fc='#4a5058' if w else cm(D[r,c]/mx),ec='none'))
      if w:continue
      d=D[r,c];ax.text(c+.5,y+.62,'ゴール' if d==0 else str(d),ha='center',va='center',fontsize=13 if d==0 else 17,fontweight='bold',color='white' if d<3 else INK)
      if d:
        a,b=min((k for k in((r-1,c),(r,c+1),(r+1,c),(r,c-1)) if k in D),key=lambda k:D[k]);dx,dy=b-c,r-a;ax.annotate('',(c+.5+.17*dx,y+.25+.12*dy),(c+.5-.17*dx,y+.25-.12*dy),arrowprops=dict(arrowstyle='-|>',color='white' if d<3 else INK,lw=1.5,shrinkA=0,shrinkB=0))
  save(fig,'fig02.png')
def fig03():
  fig,ax=plt.subplots(figsize=(9.6,4));ax.set_xlim(0,100);ax.set_ylim(0,41);ax.axis('off');ar=dict(arrowstyle='-|>',color='#333',lw=1.4,shrinkA=0,shrinkB=0)
  box(ax,0,22,31,17,'残りのコスト $V$','いまの状態から直立まで\n最も安く行くときの合計','#fff2cc','#d6b656');box(ax,41,22,30,17,'制御則（1 本）','$V$ が最も得に減る向きへ押す\n$u=-\\frac{1}{2}\\,g^\\top\\nabla V$','#dae8fc','#6c8ebf');box(ax,81,22,19,17,'振子','運動方程式は\n非線形のまま','#f5f5f5','#888')
  ax.annotate('',(41,30.5),(31,30.5),arrowprops=ar);ax.annotate('',(81,30.5),(71,30.5),arrowprops=ar);ax.plot([90.5,90.5,2.5],[22,17,17],color='#333',lw=1.4);ax.annotate('',(2.5,22),(2.5,17),arrowprops=ar);ax.text(66,17,'いまの状態',fontsize=10.5,ha='center',va='center',color=INK,bbox=dict(fc='white',ec='none',pad=2))
  box(ax,0,1,46,11,'安定性','同じ $V$ がリアプノフ関数になる','#d5e8d4','#82b366');ax.annotate('',(12,12),(12,22),arrowprops={**ar,'color':'#4c8a4a'});save(fig,'fig03.png')
def fig04():
  n=int(8/.002);fig,axs=plt.subplots(3,1,figsize=(8.2,6.4),sharex=True);fig.subplots_adjust(hspace=.34)
  for ax,ys,lab in zip(axs,([np.degrees(X[:,1]),np.degrees(X[:,2])],[X[:,0]],[U]),('角度（度）　0° が直立、180° がぶら下がり','台車の位置（m）','力（N）')):
    clean(ax);ax.axvspan(tin,8,color=GR,alpha=.10,lw=0);ax.set_title(lab,loc='left',fontsize=11,color=INK)
    for y,c in zip(ys,(BL,OR)):ax.plot(t[:n],y[:n],color=c if len(ys)>1 else INK,lw=2)
  axs[0].set_yticks([-180,0,180,360]);axs[0].legend(axs[0].lines[:2],['下の振子','上の振子'],frameon=False,fontsize=10,loc='upper right',ncol=2);axs[2].set_xlabel('時間（秒）',color=SUB);axs[2].set_xlim(0,8);save(fig,'fig04.png')
def fig05():
  fig,ax=plt.subplots(figsize=(8.2,3.9));clean(ax);n=int(8/.002);ax.axvspan(tin,8,color=GR,alpha=.10,lw=0);ax.semilogy(t[:n],Vi[:n],color=GR,lw=2.4);ax.set_xlim(0,8);ax.set_ylim(1e-9,1e3);ax.minorticks_off()
  ax.text((tin+8)/2,20,'証明した検査の範囲の中',ha='center',fontsize=11.5,color=INK);ax.set_xlabel('時間（秒）',color=SUB);ax.set_ylabel('残りのコスト $V$（対数）',color=SUB);save(fig,'fig05.png')
def fig06():
  a=np.linspace(-6,6,241);A,B_=np.meshgrid(a,a);Z=np.array([[h.Vin(np.array([0,np.radians(p),np.radians(q),0,0,0])) for p in a] for q in a])
  fig,ax=plt.subplots(figsize=(5.6,5.2));cs=ax.contour(A,B_,Z,levels=[1,3,9,30,100],colors=['#9fd6c6','#58b79f',GR,'#c3c9cf','#d8dde1'],linewidths=[1.2,1.2,2.6,1.1,1.1]);ax.contourf(A,B_,Z,levels=[0,9],colors=[GR],alpha=.16);ax.clabel(cs,fmt='%g',fontsize=9)
  ax.add_patch(Rectangle((-1,-1),2,2,fill=False,ec=BL,lw=1.6));ax.plot([-3,3],[-3,3],color=OR,lw=2.2);ax.text(1.15,-1.25,'それぞれ 1° 以内',color=BL,fontsize=10.5,va='top');ax.annotate('同じ角度で 3° 以内',(2.9,3.0),(1.0,4.9),color=OR,fontsize=10.5,ha='center',arrowprops=dict(arrowstyle='-',color=OR,lw=1))
  ax.set_xlabel('下の振子の角度（度）',color=SUB);ax.set_ylabel('上の振子の角度（度）',color=SUB);ax.set_aspect('equal');ax.set_xlim(-6,6.8);ax.set_ylim(-6,6);ax.tick_params(colors=SUB)
  for s in ax.spines.values():s.set_color('#c9ced4')
  save(fig,'fig06.png')
for f_ in(fig01,fig02,fig03,fig04,fig05,fig06):f_()
