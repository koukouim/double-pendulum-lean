"""第 6 回の図。OUT に出力先を指定する。先に camera.py story / clips / eye と lagrange.py を実行しておく"""
import pickle
from camera import *
import matplotlib;matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle,Circle
from matplotlib.animation import FuncAnimation,PillowWriter
plt.rcParams.update({'font.family':'Noto Sans CJK JP','axes.unicode_minus':False,'mathtext.fontset':'dejavuserif'})
BL,OR,GR,INK,SUB='#247de0','#f57431','#0f9d7a','#1f2328','#5f666d';OUT=os.environ.get('OUT','figs')+'/';os.makedirs(OUT,exist_ok=True)
def clean(ax,g='y'):
  for s in ax.spines:ax.spines[s].set_visible(s in('bottom','left'));ax.spines[s].set_color('#c9ced4')
  ax.tick_params(colors=SUB,length=3,labelsize=10);ax.grid(axis=g,color='#eceff2',lw=.8);ax.set_axisbelow(True)
def save(fig,n):fig.savefig(OUT+n,dpi=150,bbox_inches='tight',pad_inches=.12,facecolor='white');plt.close(fig);print(n,flush=True)
def example():
  f='example.pkl'
  if not os.path.exists(f):pickle.dump(story(1,full=True),open(f,'wb'))
  return pickle.load(open(f,'rb'))
def pend(ax):
  ax.set_xlim(-1.5,1.5);ax.set_ylim(-1.15,1.15);ax.set_aspect('equal');ax.axis('off');ax.plot([-1.15,1.15],[-.09,-.09],color='#9aa1a8',lw=1);[ax.plot([s,s],[-.09,.12],color='#9aa1a8',lw=2) for s in(-1.15,1.15)]
  c=Rectangle((0,0),.3,.1,color='#404048',zorder=2);ax.add_patch(c);l=[ax.plot([],[],color=q,lw=4,solid_capstyle='round',zorder=3)[0] for q in(BL,OR)];m=[ax.plot([],[],'o',color=q,ms=8,zorder=4)[0] for q in(BL,OR)]
  def up(p,a,b):
    c.set_xy((p-.15,-.05));x1,y1=p+.5*np.sin(a),.5*np.cos(a);x2,y2=x1+.5*np.sin(b),y1+.5*np.cos(b);l[0].set_data([p,x1],[0,y1]);l[1].set_data([x1,x2],[y1,y2]);m[0].set_data([x1],[y1]);m[1].set_data([x2],[y2])
  return up
def fig01():
  A=example()['tries'];r=np.random.default_rng(0);fig=plt.figure(figsize=(9.2,3.5),dpi=90);ax=[fig.add_axes([.012,.08,.2,.2*9.2/3.5]),fig.add_axes([.215,.0,.285,.80]),fig.add_axes([.512,.08,.2,.2*9.2/3.5]),fig.add_axes([.715,.0,.285,.80])]
  for i,(t,s) in enumerate((('1 回目','第 4 回の物体の値を信じて動かす'),('2 回目','失敗の映像から物体の値を推定し直した'))):fig.text(.012+.5*i,.925,t,fontsize=14,fontweight='bold',color=INK);fig.text(.012+.5*i,.845,s,fontsize=10.5,color=SUB);fig.text(.012+.5*i,.64,'AI が見ている画像（64×64 画素）',fontsize=9,color=SUB)
  im=[];noise=r.normal(0,SIG,(3,N,N))   # 容量を抑えるため、図では同じ雑音を使い回す
  for a in(ax[0],ax[2]):a.set_xticks([]);a.set_yticks([]);im.append(a.imshow(np.zeros((64,64,3)),interpolation='nearest'))
  up=[pend(ax[1]),pend(ax[3])];tx=fig.text(.985,.935,'',fontsize=10,color=SUB,ha='right');m=ax[1].text(0,1.02,'',ha='center',fontsize=13,fontweight='bold',color=INK);fr=list(range(0,340,4))+[339]*10
  def f(i):
    for j in(0,1):
      X=A[j]['X'];k=min(i,len(X)-1);im[j].set_data(np.clip(draw(X[k,:3])+noise,0,1).transpose(1,2,0));up[j](*X[k,:3])
    tx.set_text(f'{i*DT:.1f} 秒');m.set_text('台車が端に到達' if i>=len(A[0]['X']) else '')
  FuncAnimation(fig,f,frames=fr).save(OUT+'fig01.gif',writer=PillowWriter(fps=12));plt.close(fig);print('fig01.gif')
def fig02():
  R={int(k):np.array(v) for k,v in json.load(open('clips.json')).items()};k=sorted(R);w=[R[i].max(1) for i in k];fig,ax=plt.subplots(figsize=(7,3.7))
  for i,v in zip(k,w):ax.plot([i]*len(v),v,'o',color='#b9c0c7',ms=4.5,zorder=2)
  md=[np.median(v) for v in w];ax.plot(k,md,'-o',color=BL,lw=2.2,ms=7,zorder=3);ax.set_xscale('log');ax.set_yscale('log');ax.set_xticks(k);ax.set_xticklabels(map(str,k));ax.minorticks_off();ax.set_yticks([.1,1,10,100,1000]);ax.set_yticklabels(['0.1','1','10','100','1000']);clean(ax)
  ax.set_xlabel('ひと続きで使う画像の枚数（20 ミリ秒ごと）',fontsize=11,color=INK);ax.set_ylabel('いちばん外れた値の誤差（%）',fontsize=11,color=INK);ax.annotate('10 通りの振子の中央値',(k[3],md[3]),(8.2,60),fontsize=10.5,color=BL,arrowprops=dict(arrowstyle='-',color=BL,lw=.8));save(fig,'fig02.png')
def fig03():
  A=json.load(open('story.json'));F=[t['gap'] for a in A for t in a['tries'] if t['plan'] and not t['ok']];S=[t['gap'] for a in A for t in a['tries'] if t['plan'] and t['ok']];T=[t['gap_true'] for a in A for t in a['tries'] if t['plan']];r=np.random.default_rng(0);fig,ax=plt.subplots(figsize=(7.4,2.9))
  for y,(v,c) in enumerate(((T,'#7b858e'),(S,GR),(F,OR))):ax.plot(v,y+np.linspace(-.22,.22,len(v))[r.permutation(len(v))],'o',color=c,ms=5,alpha=.75,mec='none')
  ax.set_yticks([0,1,2]);ax.set_yticklabels(['本当の値での予測','成功した挑戦\n（信じていた値での予測）','失敗した挑戦\n（信じていた値での予測）'],fontsize=10.5);ax.set_ylim(-.5,2.5);ax.set_xlim(0,max(F)*1.06);clean(ax,'x');ax.tick_params(axis='y',colors=INK,length=0);ax.set_xlabel('予測した動きと、映像の食い違い（度、0.4 秒の区間ごとの最大）',fontsize=11,color=INK);save(fig,'fig03.png')
def fig04():
  r=np.random.default_rng(3);fig,axs=plt.subplots(1,3,figsize=(9,3.3));P=[(.24,.72),(.72,.62),(.42,.3)];tr=(.62,.27)
  for i,ax in enumerate(axs):
    ax.set_xlim(0,1);ax.set_ylim(0,1);ax.set_aspect('equal');ax.set_xticks([]);ax.set_yticks([])
    for s in ax.spines.values():s.set_color('#9aa1a8')
    ax.set_facecolor('#e9f2fd')
    for p in P[:i]:ax.add_patch(Circle(p,.2,color='white',zorder=1));ax.plot(*p,'x',color=OR,ms=9,mew=2.2,zorder=3)
    ax.plot(*tr,'*',color=GR,ms=15,zorder=4);q=P[i] if i<2 else (.66,.2);ax.plot(*q,'o',color=BL,ms=8,zorder=5);ax.set_title(('1 回目','2 回目','3 回目')[i],fontsize=12,color=INK,loc='left')
    ax.text(q[0],q[1]-.09 if i<2 else q[1]-.1,'試す値',ha='center',fontsize=9.5,color=BL)
  axs[0].text(tr[0],tr[1]+.07,'本当の値',ha='center',fontsize=9.5,color='#0b7459');axs[1].text(P[0][0],P[0][1]-.12,'消えた範囲',ha='center',fontsize=9.5,color='#b84a12');fig.tight_layout();save(fig,'fig04.png')
def fig05():
  L=[json.loads(l) for l in open('lagrange.log')];fig,axs=plt.subplots(1,2,figsize=(9,3.8),sharey=True);C=dict(known=(GR,'型を知っている','o'),lagrange=(BL,'ラグランジアン型','s'),plain=('#7b858e','力学を知らない','^'))
  for ax,key,t in zip(axs,('similar','unseen'),('失敗と似た、新しい動き','見たことのない動き（振り上げ〜直立）')):
    for k,(c,n,m) in C.items():
      x=[1,4,16];y=[np.mean([a[key] for a in L if a['kind']==k and a['n']==i]) for i in x];ax.plot(x,y,'-',color=c,lw=2);[ax.plot(a['n'],a[key],m,color=c,ms=6.5) for a in L if a['kind']==k]
    ax.set_xscale('log');ax.set_yscale('log');ax.set_xticks([1,4,16]);ax.set_xticklabels(['1','4','16']);ax.minorticks_off();ax.set_yticks([.01,.1,1,10,100]);ax.set_yticklabels(['0.01','0.1','1','10','100']);ax.set_ylim(.007,160);ax.set_xlim(.8,20);clean(ax);ax.set_title(t,loc='left',fontsize=12,color=INK);ax.set_xlabel('学習に使った失敗の回数',fontsize=11,color=INK)
  axs[0].set_ylabel('0.5 秒先の角度のずれ（度）',fontsize=11,color=INK);h=[plt.Line2D([],[],color=c,marker=m,lw=2,ms=6.5,label=n) for c,n,m in C.values()];fig.legend(handles=h,loc='lower center',ncol=3,frameon=False,fontsize=10.5,bbox_to_anchor=(.5,-.08));fig.tight_layout();save(fig,'fig05.png')
if __name__=='__main__':
  for a in(sys.argv[1:] or ['fig01','fig02','fig03','fig04','fig05']):globals()[a]()
