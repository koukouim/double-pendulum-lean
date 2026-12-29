import re,json,math,numpy as np,torch,cv2,subprocess,matplotlib
matplotlib.use('Agg');import matplotlib.pyplot as plt
from matplotlib import font_manager as fm
from matplotlib.patches import FancyBboxPatch,FancyArrowPatch
from PIL import Image,ImageDraw,ImageFont
from scipy.linalg import expm
fp='/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc';fm.fontManager.addfont(fp);plt.rcParams.update({'font.family':'Noto Sans CJK JP','font.size':12,'axes.spines.top':False,'axes.spines.right':False,'axes.unicode_minus':False,'savefig.dpi':150,'figure.facecolor':'white'})
import os;os.makedirs('figs',exist_ok=True);O='figs/';BL,OR,GR,RD='#2a6fbb','#d9822b','#6b7280','#b83a3a'
F=ImageFont.truetype(fp,17,index=0);FS=ImageFont.truetype(fp,14,index=0)
torch.set_grad_enabled(False)
from verify import get
from pend import step,render
def runx(name,a,b,T):
  m,pi=get(name);x=torch.zeros(1,6,dtype=torch.double);x[0,1:3]=torch.tensor([math.radians(a),math.radians(b)]);H=[render(x.float())]*3;X=[]
  for _ in range(T):X.append(x.clone());u=pi(m.encode(torch.stack(H[-3:],1))[:,-1]).double();x=step(x,u);x=x if x[0,1:3].abs().max()<9 else X[-1];H=[*H[-2:],render(x.float())]
  return torch.cat(X)
C=[(184,58,58),(42,111,187),(217,130,43)] # cart, lower, upper
def pic(x,n):
  I=render(x[None].float(),n)[0].permute(1,2,0).numpy();o=np.full((n,n,3),247.)
  for k in(0,1,2):o=o*(1-I[...,k:k+1])+np.array(C[k])*I[...,k:k+1]
  return o.astype(np.uint8)
def raw(x,n):return cv2.resize((render(x[None].float())[0].permute(1,2,0).numpy()*255).astype(np.uint8),(n,n),interpolation=cv2.INTER_NEAREST)
def gif(fr,name,ms):
  q=[f.quantize(64,method=2,dither=0) for f in fr];q[0].save(O+name,save_all=True,append_images=q[1:],duration=ms,loop=0,optimize=False)
def fig1():
  A,B=runx('mix1_90',2.5,1.5,125),runx('mix3',2.5,1.5,125);n=300;fr=[]
  fell=next((i for i in range(125) if A[i,1:3].abs().max()>.8),None);print('one-picture falls at',fell*.04,'three max tilt',B[:,1:3].abs().max().item()*57.3)
  for t in range(0,125,2):
    im=Image.new('RGB',(2*n+10,n+34),'white');d=ImageDraw.Draw(im);d.text((8,5),'画像 1 枚で決める',font=F,fill=(40,40,40));d.text((n+18,5),'画像 3 枚で決める',font=F,fill=(40,40,40));k=min(t,fell+5);im.paste(Image.fromarray(pic(A[k],n)),(0,34));im.paste(Image.fromarray(pic(B[t],n)),(n+10,34));d.text((8,n+10),f'{t*.04:.1f} 秒'+('　倒れた' if t>=fell else ''),font=FS,fill=(60,60,60));fr.append(im)
  gif(fr,'fig01.gif',80)
def fig2():
  f,a=plt.subplots(figsize=(9,3.9));a.set(xlim=(0,100),ylim=(0,44));a.axis('off')
  def box(x,y,w,h,s,c,fc='white'):a.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=0,rounding_size=1.2',ec=c,fc=fc,lw=1.6));a.text(x+w/2,y+h/2,s,ha='center',va='center',fontsize=11)
  def ar(p,q,c='#333',s='-|>',cs=None):a.add_patch(FancyArrowPatch(p,q,arrowstyle=s,mutation_scale=13,color=c,lw=1.5,connectionstyle=cs or 'arc3',shrinkA=0,shrinkB=0))
  box(1,24,17,13,'映像\n64×64 画素\n（3 枚）',GR);box(27,24,17,13,'エンコーダ\n画像を縮める',BL,'#eef4fb');box(53,24,17,13,'潜在状態 z\n32 個の数',BL,'#eef4fb');box(79,24,19,13,'予測\n次の z を当てる',BL,'#eef4fb')
  ar((18,30.5),(27,30.5));ar((44,30.5),(53,30.5));ar((70,30.5),(79,30.5));ar((88.5,37),(61.5,37),BL,cs='arc3,rad=.32');a.text(75,43,'くり返すと、想像の中で先へ進める',ha='center',fontsize=10.5,color=BL)
  box(53,4,17,11,'制御器\n力を決める',OR,'#fdf3e7');ar((61.5,24),(61.5,15));ar((70,9.5),(88.5,24),OR,cs='angle,angleA=0,angleB=90');a.text(90,17,'力',color=OR);ar((53,9.5),(9.5,24),OR,cs='angle,angleA=180,angleB=90');a.text(30,11.2,'台車を押す（40 ミリ秒ごと）',ha='center',color=OR,fontsize=10.5)
  f.savefig(O+'fig02.png',bbox_inches='tight');plt.close()
def fig3():
  one=[1.0,.999,.996,.046,.109,.042];three=[1.0,.999,.997,.992,.996,.986];L=['台車の\n位置','下の棒の\n角度','上の棒の\n角度','台車の\n速度','下の棒の\n角速度','上の棒の\n角速度']
  f,a=plt.subplots(figsize=(8.6,3.7));x=np.arange(6);w=.36;b1=a.bar(x-w/2,one,w,color=OR,label='画像 1 枚');b3=a.bar(x+w/2,three,w,color=BL,label='画像 3 枚')
  for b in(b1,b3):a.bar_label(b,fmt='%.2f',fontsize=10,padding=2)
  a.set_xticks(x,L);a.set_ylabel('読み出しの正確さ（R²）');a.set_ylim(0,1.12);a.axvline(2.5,color='#bbb',lw=1,ls=':');a.legend(frameon=False,loc='upper center',bbox_to_anchor=(.5,1.16),ncol=2);f.savefig(O+'fig03.png',bbox_inches='tight');plt.close()
def fig4():
  t=np.linspace(0,6,400);y=np.exp(-.55*t)*np.cos(2.6*t)*8;f,a=plt.subplots(1,2,figsize=(9,3.3),sharey=True)
  for k,(z,c,s) in enumerate(((y,BL,'直立へ近づいていく動き（もし、あれば）'),(y[::-1],RD,'それを逆再生した動き'))):
    a[k].plot(t,z,color=c,lw=2);a[k].axhline(0,color='#999',lw=1,ls=':');a[k].set_title(s,fontsize=12);a[k].set_xlabel('時間');a[k].set_xticks([]);a[k].plot(t[0],z[0],'o',color=c);a[k].annotate('直立',(5.9,0),(5.55,1.0),fontsize=10,color='#666')
  a[0].set_ylabel('棒の傾き');a[0].set_yticks([]);a[1].annotate('直立のすぐ近くから出発して',(0.1,.3),(.2,4.6),arrowprops=dict(arrowstyle='->',color='#444'),fontsize=11);a[1].annotate('離れていく',(5.72,4.2),(3.2,7),arrowprops=dict(arrowstyle='->',color='#444'),fontsize=11);f.tight_layout();f.savefig(O+'fig04.png',bbox_inches='tight');plt.close()
def fig5():
  G=np.array([[0,-98/25,0],[0,1176/25,-98/5],[0,-196/5,196/5]]);H=np.zeros((7,7));H[:3,3:6]=np.eye(3);H[3:6,:3]=G;H[3:6,6]=[1,-2,0];tr=np.trace(expm(.04*H)[:6,:6]);print('trace A at 40 ms',tr)
  x=np.linspace(-.6,.6,200);f,a=plt.subplots(1,2,figsize=(9,3.5),sharex=True)
  a[0].plot(x,1-x,color=BL,lw=2);a[0].axhline(1,color='#888',ls=':');a[0].fill_between(x,.35,1.65,where=x>0,color=BL,alpha=.13,lw=0);a[0].set_title('条件 1：行列式が 1 以下',fontsize=12);a[0].set_ylabel('行列式');a[0].set_ylim(.35,1.65);a[0].text(.3,.45,'g ≥ 0 が必要',ha='center',color=BL)
  a[1].plot(x,tr+x,color=OR,lw=2);a[1].axhline(6,color='#888',ls=':');a[1].fill_between(x,5.45,6.85,where=x<6-tr,color=OR,alpha=.16,lw=0);a[1].set_title('条件 2：対角の和が 6 以下',fontsize=12);a[1].set_ylabel('対角の和');a[1].set_ylim(5.45,6.85);a[1].text(-.37,6.68,f'g ≤ {6-tr:.2f} が必要'.replace('-','−'),ha='center',color=OR)
  for q in a:q.axvline(0,color='#ccc',lw=.8);q.set_xlabel('g（力の決め方で決まる 1 つの数）')
  f.tight_layout();f.savefig(O+'fig05.png',bbox_inches='tight');plt.close()
def fig6():
  f,a=plt.subplots(figsize=(8.2,3.5));p=re.compile(r'round (\d+): .*mean ([\d.]+)s')
  for n,c,s in(('mix1_90',OR,'画像 1 枚'),('mix3',BL,'画像 3 枚')):
    q=[(int(m[1])+1,float(m[2])) for m in map(p.search,open(f'loop_{n}.log')) if m][:12];print(n,q);a.plot(*zip(*q),'o-',color=c,lw=2,ms=5);a.text(q[-1][0]+.25,q[-1][1],s,color=c,va='center')
  a.axhline(4,color='#999',ls=':',lw=1);a.text(1,3.82,'試した時間の上限（4 秒）',fontsize=10,color='#666',va='top');a.set(xlabel='練習と学び直しの周回',ylim=(0,4.25),xlim=(.6,14));a.set_ylabel('倒れるまでの時間（平均、秒）');a.set_xticks(range(1,13));f.savefig(O+'fig06.png',bbox_inches='tight');plt.close()
def fig7():
  m,pi=get('near3');g=np.arange(-5,5.1,1.);A,B=np.meshgrid(g,g,indexing='ij');n=A.size;x=torch.zeros(n,6,dtype=torch.double);x[:,1]=torch.tensor(np.radians(A.ravel()));x[:,2]=torch.tensor(np.radians(B.ravel()));H=[render(x.float())]*3;ok=torch.ones(n,dtype=torch.bool)
  for t in range(250):x=step(x,pi(m.encode(torch.stack(H[-3:],1))[:,-1]).double());ok&=(x[:,1:3].abs().amax(1)<=.8)&(x[:,0].abs()<=1);x[~ok]=0;H=[*H[-2:],render(x.float())]
  k=ok.numpy();d=abs(A-B).ravel();print('map held',k.sum(),'of',n,'diff<=2',k[d<=2].sum(),(d<=2).sum(),'diff>=3',k[d>=3].sum(),(d>=3).sum());f,a=plt.subplots(figsize=(5.6,5));a.plot([-5.5,5.5],[-5.5,5.5],color='#ccc',lw=1,zorder=0);a.scatter(A.ravel()[k],B.ravel()[k],s=70,color=BL,label='10 秒立ち続けた');a.scatter(A.ravel()[~k],B.ravel()[~k],s=60,color=RD,marker='x',lw=2,label='倒れた');a.set(xlabel='下の棒の、最初の傾き（度）',ylabel='上の棒の、最初の傾き（度）',xlim=(-5.7,5.7),ylim=(-5.7,5.7));a.set_aspect('equal');a.legend(frameon=False,loc='upper center',bbox_to_anchor=(.5,1.12),ncol=2);f.savefig(O+'fig07.png',bbox_inches='tight');plt.close()
def fig8():
  S,_,_,on,up,tr=torch.load('final_9001_5.pt');i=[j for j in range(24) if up[j]>=5 and tr[j]==1][0];s=S[i][:200];h=on[i].item();n=300;fr=[]
  for t in range(0,200,2):
    im=Image.new('RGB',(2*n+10,n+34),'white');d=ImageDraw.Draw(im);d.text((8,5),'AI が見ている映像（64×64 画素）',font=F,fill=(40,40,40));d.text((n+18,5),f'{t*.04:.1f} 秒　'+('計画して振り上げる' if t<h else '受け止めて立ち続ける'),font=F,fill=(40,40,40));im.paste(Image.fromarray(raw(s[t],n)),(0,34));im.paste(Image.fromarray(pic(s[t],n)),(n+10,34));fr.append(im)
  gif(fr,'fig08.gif',80)
import sys
for g in([globals()[a] for a in sys.argv[1:]] or [fig1,fig2,fig3,fig4,fig5,fig6,fig7,fig8]):g()
