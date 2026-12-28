"""第 5 回の記事の図。先に swingup.py, damper_cert.py, damper_break.py を実行する。OUT に出力先を指定する"""
import swingup_figs as S
from swingup_figs import *
from relearn_demo import *
from damper_break import catch,rate,KI as KOLD,PO,par
import damper_break as B_
OUT=S.OUT
def fsave(fig,n):fig.savefig(OUT+n,dpi=150,bbox_inches='tight',pad_inches=.12,facecolor='white');plt.close(fig);print(n,flush=True)
AF=par(.05)
def data():
  p=OUT+'../story.pkl';import pickle
  if os.path.exists(p):return pickle.load(open(p,'rb'))
  D=np.load('swingup.npz');X,U=D['X2'],D['U2'];Ks,K=gains(NOM,X,U);rng=np.random.default_rng(1);d0=rng.uniform(-1,1,(2,1))
  # 第 4 回：抵抗なし。W の検査で第 1 回の制御器へ
  x=np.zeros((6,1));x[1:3]=np.pi+np.radians(d0);H=[];on=False
  for k in range(400):
    on=on or (x[:,0]@PO@x[:,0]<1000);u=float(np.clip(U[k]-Ks[k]@(x[:,0]-X[:,k]) if k<150 else -K@x[:,0],-20,20))
    for _ in range(10):
      if on:u=float(np.clip(-KOLD@x[:,0],-20,20))
      H.append(np.r_[x[:,0],u]);x=step(x,u,NOM,.002)
  o=story((.05,.05),1);r=dict(before=np.array(H),fail=o[0]['H'],win=o[-1]['H'],on=o[-1]['on'],story=o);pickle.dump(r,open(p,'wb'));return r
def fig01():
  d=data();Hs=[d['before'][::10],d['fail'][::10],d['win'][::10]];W1=1.45;fig,axs=plt.subplots(1,3,figsize=(9.6,4.0),dpi=100);fig.subplots_adjust(0,0,1,.84,.02);up=[pend(a,W1) for a in axs]
  for q,t,s in((.012,'第 4 回の振子','抵抗なし'),(.347,'抵抗が加わったあと','同じ制御器'),(.682,'学び直したあと','1 回の失敗から作り直した')):fig.text(q,.935,t,fontsize=13,fontweight='bold',color=INK);fig.text(q,.88,s,fontsize=9.5,color=SUB)
  tx=fig.text(.945,.945,'',fontsize=10,color=SUB);m=axs[1].text(0,.95,'',ha='center',fontsize=14,fontweight='bold',color=INK);n=axs[2].text(0,1.16,'',ha='center',fontsize=11,color=SUB);fr=list(range(0,270,3))+[269]*12;L=len(Hs[1])
  def f_(i):
    k=fr[i];[u(*h[min(k,len(h)-1),:3]) for u,h in zip(up,Hs)];tx.set_text(f'{k*.02:.1f} 秒');m.set_text('台車が端に達した' if k>=L-1 else '');n.set_text('保証つきの制御器' if k*.02>=d['on'] else '振り上げ中')
  FuncAnimation(fig,f_,len(fr)).save(OUT+'fig01.gif',PillowWriter(fps=16));f_(len(fr)-1);fig.savefig(OUT+'../f1.png');plt.close(fig);print('fail at',L*.02,'on',d['on'])
def fig02():
  fig,ax=plt.subplots(figsize=(8.2,3.6));clean(ax);c=np.linspace(0,.08,161);ax.axvspan(.038,.062,color=GR,alpha=.12,lw=0)
  for K,co,l,y in((KOLD,OR,'第 1 回の制御器',.92),(np.array([3,-541,615,8,-12,77.]),BL,'作り直した制御器',-.62)):
    r=[rate(v,K) for v in c];ax.plot(c,r,color=co,lw=2);ax.text(.0805,r[-1],l,fontsize=11,va='center',color=INK)
  ax.axhline(0,color=INK,lw=1,ls=(0,(4,3)));ax.text(.001,.12,'0 より上：離れていく',fontsize=10.5,color=INK);ax.text(.05,3.75,'保証の対象\n0.038〜0.062',ha='center',fontsize=10.5,color=INK,va='top')
  ax.set_xlim(0,.1);ax.set_xticks([0,.02,.04,.06,.08]);ax.set_xlabel('ヒンジの抵抗 $c_1=c_2$（N·m·s/rad）',color=SUB);ax.set_ylabel('離れる速さ（1/秒）',color=SUB);fsave(fig,'fig02.png')
def fig03():
  fig,ax=plt.subplots(figsize=(8.2,3.6));clean(ax)
  for c,co,l in((0,BL,'抵抗 0：戻る'),(.05,OR,'抵抗 0.05：範囲の外へ')):
    H,_=catch(c,1,KOLD,3.);w=np.einsum('ti,ij,tj->t',H[:,:6],PO,H[:,:6]);t=np.arange(len(w))*.002;ax.semilogy(t,w,color=co,lw=2);print(c,'W=1000 到達',t[np.argmax(w>1000)] if (w>1000).any() else None)
  ax.axhline(1000,color=INK,lw=1.2,ls=(0,(4,3)));ax.text(2.98,1250,'第 4 回の範囲の端（W = 1000）',ha='right',fontsize=10.5,color=INK);ax.text(1.55,2e5,'抵抗 0.05',fontsize=11,color=INK,ha='right');ax.text(2.2,3,'抵抗 0',fontsize=11,color=INK);ax.set_ylim(1e-1,3e6);ax.set_xlim(0,3);ax.set_xlabel('時間（秒）',color=SUB);ax.set_ylabel('$W$（対数目盛り）',color=SUB);fsave(fig,'fig03.png')
def fig04():
  H=data()['win'][:2000];t=np.arange(len(H))*.002;w=np.r_[0,np.cumsum(H[:-1,6]*np.diff(H[:,0]))];D=np.cumsum(.05*H[:,4]**2+.05*(H[:,4]-H[:,5])**2)*.002
  fig,ax=plt.subplots(figsize=(8.2,3.7));clean(ax);ax.plot(t,w,color=BL,lw=2);ax.plot(t,D,color=OR,lw=2);ax.axhline(5.88,color=SUB,lw=1,ls=(0,(4,3)));ax.text(.03,6.05,'抵抗がないときの仕事：5.88 J',fontsize=10.5,color=INK)
  ax.text(3.95,w[-1]+.25,f'力がした仕事 {w[-1]:.1f} J',ha='right',fontsize=11,color=INK);ax.text(3.95,D[-1]-1.05,f'抵抗に奪われた分 {D[-1]:.1f} J',ha='right',fontsize=11,color=INK);ax.set_xlim(0,4);ax.set_xlabel('時間（秒）',color=SUB);ax.set_ylabel('J',color=SUB);fsave(fig,'fig04.png');print('W-D',w[-1]-D[-1])
def region2(rows):
  A=np.concatenate([r[0] for r in rows]);b=np.concatenate([r[1] for r in rows]);P=[]
  for th in np.linspace(0,2*np.pi,48,endpoint=False):
    v=np.array([0,0,0,np.cos(th),np.sin(th)]);n=np.linalg.norm(A*np.array([1,.4,.2,.05,.05]),axis=1);k=n>1e-9;P.append((v[3],v[4],bound(A[k]/n[k,None],b[k]/n[k],v)))
  Q=[]
  for i in range(len(P)):
    (a,b_,c),(d,e_,f)=P[i],P[(i+1)%len(P)];Q.append(np.linalg.solve([[a,b_],[d,e_]],[c,f]))
  return np.array(Q)
def fig05():
  o=data()['story'];r1=candidates(o[0]['Y'],o[0]['V']);k=round(o[-1]['on']/DT);r2=candidates(o[-1]['Y'][:k+1],o[-1]['V'][:k]);fig,ax=plt.subplots(figsize=(5.6,5.2))
  ax.add_patch(Rectangle((.038,.038),.024,.024,fc=GR,alpha=.13,lw=0));ax.text(.0384,.0613,'保証の対象',fontsize=10.5,color=INK,va='top')
  for rows,co,al in(([r1],'#cfe2f8',1),([r1,r2],BL,.75)):q=region2(rows);ax.fill(*q.T,color=co,alpha=al,lw=0);print(q.min(0),q.max(0))
  ax.plot(.05,.05,'o',ms=9,color='white',mec=INK,mew=1.5);ax.annotate('本当の値',(.05,.05),(.0535,.0455),fontsize=10.5,color=INK,arrowprops=dict(arrowstyle='-',color=SUB,lw=1))
  ax.set_xlim(.034,.066);ax.set_ylim(.034,.066);ax.set_aspect('equal');ax.set_xticks([.04,.05,.06]);ax.set_yticks([.04,.05,.06]);ax.tick_params(colors=SUB,length=3)
  for s in ax.spines.values():s.set_color('#c9ced4')
  ax.set_xlabel('下のヒンジの抵抗 $c_1$',color=SUB);ax.set_ylabel('上のヒンジの抵抗 $c_2$',color=SUB);fsave(fig,'fig05.png')
def fig06():
  g=np.arange(-20,20.01,.5);a,b=np.meshgrid(g,g);x=np.zeros((6,a.size));x[1],x[2]=np.radians(a.ravel()),np.radians(b.ravel());dead=np.zeros(a.size,bool)
  for k in range(3000):
    x=step(x,-KN@x,AF,.004);bad=~np.isfinite(x).all(0)|(abs(x[1:3]).max(0)>2)|(abs(x).max(0)>100);dead|=bad;x[:,bad]=0
  ok=(~dead&(abs(x[1:3]).max(0)<.05)).reshape(a.shape);t=np.linspace(0,2*np.pi,400);el=lambda P:np.degrees(np.linalg.cholesky(np.linalg.inv(P[1:3,1:3]/1000))@np.array([np.cos(t),np.sin(t)]))
  fig,axs=plt.subplots(1,2,figsize=(9.4,4.7));fig.subplots_adjust(wspace=.25)
  for ax,L in zip(axs,(20,6.5)):
    ax.contourf(g,g,ok.astype(float),levels=[.5,1.5],colors=['#cfe2f8']);ax.fill(*el(PN),color=GR,alpha=.85,lw=0);ax.plot(*el(PO),color=OR,lw=1.8,ls=(0,(4,2)));ax.set_xlim(-L,L);ax.set_ylim(-L,L);ax.set_aspect('equal');ax.tick_params(colors=SUB,length=3);ax.set_xlabel('下の振子の傾き（度）',color=SUB);ax.set_ylabel('上の振子の傾き（度）',color=SUB)
    for s in ax.spines.values():s.set_color('#c9ced4')
  axs[0].text(-19,18.5,'水色：シミュレーションで\n戻った範囲',fontsize=10.5,va='top',color=INK);axs[0].text(-.5,-18.5,'緑：新しく証明した範囲\n橙の破線：第 4 回の範囲',fontsize=10.5,color=INK);axs[1].plot([3,-3],[3,-3],'o',color='white',mec=INK,ms=6);axs[1].text(1.3,3.3,'同じ向きに 3°',fontsize=10.5,color=INK,ha='right')
  axs[0].set_title('全体',loc='left',fontsize=12,color=INK);axs[1].set_title('中央を拡大',loc='left',fontsize=12,color=INK);fsave(fig,'fig06.png');print('sim same',g[np.diag(ok)].max(),'opp',g[np.diag(ok[::-1])].max())
def fig07():
  fig,ax=plt.subplots(figsize=(9.6,3.9));ax.set_xlim(0,100);ax.set_ylim(0,41);ax.axis('off');O=('#ffe6cc','#d79b00');Bc=('#dae8fc','#6c8ebf');G=('#d5e8d4','#82b366')
  box(ax,0,24,21,13,'振り上げる','失敗してもよい',*O);box(ax,28,24,21,13,'検査 1','残った候補がすべて\n保証の対象か',*Bc);box(ax,56,24,18,13,'検査 2','$W_{\\mathrm{new}} < 1000$ か',*Bc);box(ax,81,24,19,13,'引き継ぐ','このあと倒れない\n（Lean で証明）',*G);box(ax,14,1,35,13,'学び直す','ありえない候補を消し、\n軌道と制御器を作り直す',*O)
  arr(ax,[(21,30.5),(28,30.5)]);arr(ax,[(49,30.5),(56,30.5)],'はい',(52.5,33));arr(ax,[(74,30.5),(81,30.5)],'はい',(77.5,33));arr(ax,[(38.5,24),(38.5,14)],'いいえ',(38.5,19));arr(ax,[(65,24),(65,7.5),(49,7.5)],'いいえ',(65,16));arr(ax,[(14,7.5),(7,7.5),(7,24)]);fsave(fig,'fig07.png')
if __name__=='__main__':
  import sys
  for k in(sys.argv[1:] or [f'fig0{i}' for i in range(1,8)]):globals()[k]()
