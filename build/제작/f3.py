"""3 실뜨기. 굵기가 같은 줄 하나를 구부려 만든다. 줄은 곧은 줄과 원호뿐이라 어디서나 굵기가 똑같다
  고리   짧은 획은 모두 고리다. 고리는 손가락 하나에 감긴 크기(R0)로 어느 글자에서나 같다
  굽이   꺾이는 곳은 될 수 있는 대로 크게(B) 휜다
  자리   고리는 낱자를 알아보게 하는 곧은 변을 가리지 않는다. 누운 ㅁ은 옆구리에, ㅍ은 발치에 달아 지붕이 반듯하다. 누운 낱자에서 지붕 위로 귀가 솟는 것은 ㅂ뿐이다
  엇갈림 줄은 서로 붙지 않는다. 지나갈 때는 위 줄이 이어지고 아래 줄은 위 줄과 나란히 틈(g)을 두고 끊긴다
길은 thread()에 꺾은선으로 적는다: 점 뒤에 'b',반지름이면 굽이, 'o',반지름이면 고리"""
import functools
from core import *
from han import *
from vec import ell,minus,orient
try: from 채움 import UNIT      # 단위 글자의 목록(빌려 쓰기만 한다)
except Exception: UNIT={}
EN,KO,WT='Siltteugi','실뜨기체',300
CAP,XH,SB,SP=700,480,72,255      # 대문자 높이, 소문자 높이, 곧은 옆의 여백, 낱말 사이
# ───── 길
def cr(u,v): return u[0]*v[1]-u[1]*v[0]
def dt(u,v): return u[0]*v[0]+u[1]*v[1]
def arcs(cx,cy,r,a0,a1):
    """a0에서 a1까지의 원호(도). 위아래와 양옆 끝점에서 토막을 낸다"""
    s=1 if a1>a0 else -1; A=[a0]+[k*90 for k in range(-12,13)[::s] if (k*90-a0)*s>7 and (a1-k*90)*s>7]+[a1]; o=[]
    for p,q in zip(A,A[1:]):
        d=math.radians(q-p); a=math.radians(p); b=a+d; h=4/3*math.tan(d/4)*r; ca,sa,cb,sb=math.cos(a),math.sin(a),math.cos(b),math.sin(b); u,v=(cx+r*ca,cy+r*sa),(cx+r*cb,cy+r*sb)
        o.append((u,(u[0]-h*sa,u[1]+h*ca),(v[0]+h*sb,v[1]-h*cb),v))
    return o
def turn(p,u,v,r,far=False):
    """p에 방향 u로 들어와 v로 나가는 반지름 r의 호. far이면 먼 쪽으로 돈다"""
    s=1 if cr(u,v)>0 else -1; d=math.degrees(math.acos(max(-1,min(1,dt(u,v)))))
    if far: s=-s; d=360-d
    c=add(p,(-u[1]*s,u[0]*s),r); a=math.degrees(math.atan2(p[1]-c[1],p[0]-c[0])); return arcs(c[0],c[1],r,a,a+s*d)
def thread(P):
    """꺾은선 P를 (길, [(들어온 줄의 자리, 나간 줄의 자리)])로"""
    n=len(P); D=[unit(sub(P[i+1],P[i])) for i in range(n-1)]; L=[math.dist(P[i][:2],P[i+1][:2]) for i in range(n-1)]; e=[0]*n; r=[0]*n
    for i in range(1,n-1):
        if len(P[i])>2 and P[i][2]=='b': r[i]=P[i][3]; e[i]=r[i]*math.tan(math.acos(max(-1,min(1,dt(D[i-1],D[i]))))/2)
    for _ in range(3):
        for i in range(n-1):
            q=e[i]+e[i+1]
            if q>L[i]>0:
                for j in(i,i+1): r[j]*=L[i]/q; e[j]*=L[i]/q
    S=[]; X=[]; l=0; q=P[0][:2]
    def go(c):
        nonlocal l
        for k in c:
            if math.dist(k[0],k[3])>.02: S.append(k); l+=clen(k)
    for i in range(1,n-1):
        p=P[i][:2]; u,v=D[i-1],D[i]
        if len(P[i])<3: go([seg(q,p)]); q=p
        elif P[i][2]=='b':
            a=add(p,u,-e[i]); go([seg(q,a)])
            if r[i]>.5: go(turn(a,u,v,r[i])); q=add(p,v,e[i])
            else: q=p
        else: t=P[i][3]/math.tan(math.acos(max(-1,min(1,-dt(u,v))))/2); a=add(p,u,t); l0=l+math.dist(q,p); go([seg(q,a)]); go(turn(a,u,v,P[i][3],True)); q=add(p,v,-t); X.append((l0,l+t))
    go([seg(q,P[-1][:2])]); return S,X
class Str:
    """길이로 짚는 길. 닫힌 길은 한 바퀴를 넘어가도 된다"""
    def __init__(s,S,closed=False):
        s.S=S; s.L=[0]; s.cl=closed
        for c in S: s.L.append(s.L[-1]+clen(c))
        s.T=s.L[-1]
    def at(s,l):
        if s.cl: l%=s.T
        m=min(max(l,0),s.T); i=0
        while i<len(s.S)-1 and s.L[i+1]<m: i+=1
        t=(m-s.L[i])/max(1e-9,s.L[i+1]-s.L[i]); p,u=at(s.S[i],t),tan(s.S[i],t); return (add(p,u,l-m),u) if l!=m else (p,u)
    def part(s,a,b):
        if s.cl:
            k=math.floor(a/s.T)*s.T; a-=k; b-=k
            if b>s.T+1e-6: return s.span(a,s.T)+s.part(0,b-s.T)
        return s.span(max(a,0),min(b,s.T))
    def span(s,a,b):
        o=[]
        for i,c in enumerate(s.S):
            p,q=s.L[i],s.L[i+1]
            if q<=a+1e-6 or p>=b-1e-6: continue
            u,v=max(0,(a-p)/(q-p)),min(1,(b-p)/(q-p))
            if v<1: c=cutc(c,v)[0]
            if u>0: c=cutc(c,u/v)[1]
            o.append(c)
        return o
    def find(s,p):
        """점 p에 가장 가까운 자리"""
        d=lambda l:math.dist(s.at(l)[0],p); n=int(s.T/14)+2; l=min((s.T*i/n for i in range(n+1)),key=d); h=s.T/n
        for _ in range(12): h*=.5; l=min((l-h,l,l+h),key=d)
        return l
def near(O,lo):
    """위 줄 O의 lo 언저리까지의 거리"""
    Q=[O.at(lo+k*8)[0] for k in range(-20,21)]; E=[(a,sub(b,a)) for a,b in zip(Q,Q[1:])]; E=[(a,e,dt(e,e) or 1) for a,e in E]
    def f(p):
        m=1e18
        for a,e,n in E:
            x,y=p[0]-a[0],p[1]-a[1]; k=(x*e[0]+y*e[1])/n; k=0 if k<0 else 1 if k>1 else k; x-=e[0]*k; y-=e[1]*k; z=x*x+y*y
            if z<m: m=z
        return math.sqrt(m)
    return f
TIP=1.35
def edges(T,l,s,w,f,h,tip=9):
    """줄 T의 자리 l에서 s쪽으로 가며 (왼쪽, 오른쪽) 가장자리가 저마다 f로 재어 h만큼 벗어나는 자리. 자른 면의 가운데도 h보다 가까우면 더 물린다"""
    def e(q,x): p,t=T.at(x); return p[0]-t[1]*q*w/2,p[1]+t[0]*q*w/2
    a=cut(T,l,s,e,f,h); p,q=e(1,a[0]),e(-1,a[1]); d=h-min(f(lerp(p,q,k)) for k in(.3,.5,.7)); a=a if d<.6 else cut(T,l,s,e,f,h+d); m=tip*w      # tip: 좁은 각에서 바늘처럼 길어지는 끝의 한도(굵기의 몇 배)
    if abs(a[0]-a[1])>m: k=0 if (a[0]-a[1])*s<0 else 1; a[k]=a[1-k]-s*m
    return a
def cut(T,l,s,e,f,h):
    o=[]
    for q in(1,-1):
        g=lambda x:f(e(q,l+s*x))
        x=0
        while x<420 and g(x)<h: x+=9
        a,b=max(0,x-9),x
        for _ in range(8):
            c=(a+b)/2
            if g(c)<h: a=c
            else: b=c
        o.append(l+s*b)
    return o
def flat(c): d=sub(c[3],c[0]); return max(abs(cr(sub(c[1],c[0]),d)),abs(cr(sub(c[2],c[0]),d)))<.05*(math.hypot(*d) or 1)      # 곧은 토막인가
def tidy(o,m=9):
    """굽이와 굽이 사이에 남은 아주 짧은 곧은 토막을 두 굽이에 반씩 넘긴다. 정수로 다듬을 때 턱이 지지 않게"""
    o=[list(c) for c in o]; i=1
    while i<len(o)-1:
        p,c,n=o[i-1:i+2]
        if math.dist(c[0],c[3])<m and flat(c) and not flat(p) and not flat(n): q=lerp(c[0],c[3],.5); p[2]=add(p[2],sub(q,p[3])); n[1]=add(n[1],sub(q,n[0])); p[3]=n[0]=q; o.pop(i)
        else: i+=1
    return o
def rib(T,w,a=None,b=None):
    """줄 T의 한 토막. a와 b는 (왼쪽, 오른쪽) 가장자리의 처음과 끝"""
    a=a or(0,0); b=b or(T.T,T.T); p=Path(); P=p.getPen()
    def side(q,u,v):
        o=[]
        for c in T.part(u,v):
            s,e=tan(c,0),tan(c,1); A=(c[0][0]-s[1]*q*w/2,c[0][1]+s[0]*q*w/2); B=(c[3][0]-e[1]*q*w/2,c[3][1]+e[0]*q*w/2); k=math.dist(A,B)/(math.dist(c[0],c[3]) or 1); o.append((A,add(A,s,math.dist(c[0],c[1])*k),add(B,e,-math.dist(c[2],c[3])*k),B))
        return tidy(o)
    def run(o):
        for c in o:
            P.lineTo(c[3]) if flat(c) else P.curveTo(*c[1:])
    L,R=side(1,a[0],b[0]),side(-1,a[1],b[1])
    if not L or not R: return p
    P.moveTo(R[0][0]); run(R); P.lineTo(L[-1][3]); run(back(L)); P.closePath(); return p
def weave(P,X,w,g):
    """P: [(길, 닫혔나)], X: [((아래 길, 자리),(위 길, 자리))]. 아래 줄을 끊어 조각으로 돌려준다"""
    T=[Str(*p) for p in P]; C=[[] for _ in P]; out=[]; h=w/2+g
    for (i,l),(j,m) in X: f=near(T[j],m); C[i].append((edges(T[i],l,-1,w,f,h,TIP),edges(T[i],l,1,w,f,h,TIP)))
    for t,c in zip(T,C):
        c.sort(key=lambda k:sum(k[0]))
        if not c: out.append(stroke(t.S,w,closed=True,ang=91) if t.cl else rib(t,w)); continue
        a=[k[1] for k in c]; b=[k[0] for k in c]
        if t.cl: b=b[1:]+[[z+t.T for z in b[0]]]
        else: a=[(0,0)]+a; b=b+[(t.T,t.T)]
        out+=[rib(t,w,u,v) for u,v in zip(a,b) if min(v[0]-u[0],v[1]-u[1])>.3*w]
    return out
def pin(p,ax,out,R):
    """곧은 줄의 p에서 out 쪽으로 고리를 집어 올린다. ax는 줄이 가는 방향. run()이 풀어 그린다"""
    return [('pin',p,ax,out,R)]
OFF=.36
def pull(p,ax,out,R,L):
    """pin처럼 집어 올리되 L까지 길게 뽑은 고리. 가운데 획이 긴 ㅋㅌ에 쓴다. L은 줄의 한가운데에서 고리 끝(한가운데)까지"""
    return [('pull',p,ax,out,R,L)]
def unpin(q):
    """pin과 pull을 푼다: (들어온 줄의 끝, 나가는 줄의 점들)"""
    k,p,ax,out,R=q[:5]; z=OFF*R; f=lambda a,b:add(add(p,out,a),ax,b); tail=(*f(0,z),'b',R*.86)
    if k=='pin': return f(0,z),[f(0,-z),(*f(z,0),'o',R),tail]
    L=q[5]; return f(0,z),[f(0,-z),(*f(z+R,R),'b',R*1.3),(*f(L,R),'b',R),(*f(L,-R),'b',R),(*f(z+R,-R),'b',R*1.3),tail]
def wires(P):
    """꺾은선 하나를 (길들, 엇갈림들)로. pin과 pull에서 줄이 나뉘고, 들어온 줄은 나간 줄 밑으로 곧게 들어간다"""
    L=[[]]; W=[]; T=[]; X=[]
    for q in P:
        if q[0] not in('pin','pull'): L[-1].append(q); continue
        a,b=unpin(q); L[-1].append(a); L.append(b); W.append(q)
    for i,k in enumerate(L):
        S,x=thread(k); T.append(S)
        if i:
            q=W[i-1]
            if q[0]=='pull': t=Str(S); c=add(q[1],q[3],OFF*q[4]); x=[(OFF*q[4]*math.sqrt(2),min((t.T*(.5+.5*j/80) for j in range(81)),key=lambda l:math.dist(t.at(l)[0],c)))]+x      # 긴 고리의 목
            X.append(((i-1,length(T[i-1])),(i,x[0][1])))
        X+=[((i,a),(i,b)) for a,b in x]
    return T,X
def reachof(R): return R*(OFF+math.sqrt(2)+1)      # 줄의 한가운데에서 고리 바깥 줄의 한가운데까지
def oval(cx,cy,a,b):
    """반원 둘을 곧은 줄로 이은 동그라미. 맨 위에서 시작해 반시계로 돈다"""
    r=min(a,b); x,y=a-r,b-r; c=lambda sx,sy,p,q:arcs(cx+sx*x,cy+sy*y,r,p,q); l=lambda *q:pts(*[(cx+u,cy+v) for u,v in q])
    if x>1: return l((0,b),(-x,b))+c(-1,0,90,270)+l((-x,-b),(x,-b))+c(1,0,270,450)+l((x,b),(0,b))
    if y>1: return c(0,1,90,180)+l((-a,y),(-a,-y))+c(0,-1,180,360)+l((a,-y),(a,y))+c(0,1,360,450)
    return arcs(cx,cy,r,90,450)
class Wire(Han):
    tv,th=48,48; slit=38; fill=.12; tone=.42,.91,1.1
    g=16; R0=84; E0=66; B=190; rk=1; qx=1
    GAP=.125; lace=True; share=False
    GG=.72,.5,.64      # ㄲ의 다리가 눕는 폭(홀로, 받침 위)과 귀의 크기. 좁은 자리에서도 ㄱ과 같은 굽이로 보이게 크게 휜다
    KA=36,30; KR=.62; KZ=4      # ㅋ의 발이 흐르는 각도(홀로, 받침 위), 그 굽이가 차지하는 높이의 몫, 고리와 굽이 사이
    TT=.82,.64; KK=.82,.7; LL=.74      # ㅌㅋ의 가운데 획(긴 고리)의 길이(홀로, 받침이 있어 빽빽할 때)와 반지름(고리의 몇 배)
    KB=.57; KM=.62      # 콧 큰 쾅, 콰 쾌 쾨의 ㅋ: 바로 밑에 선 ㅗ의 고리와 엉기지 않게 긴 고리를 짧게 해 비켜선다
    def long(s,k,pos):
        if k is s.KK and (pos=='BT' or pos in('M','MT') and s.o['hv']=='ㅗ'): return s.KM if pos=='M' else s.KB
        return k[pos[:2] in('RT','BT','MT') or pos[0] in 'TLS']
    ex=20; lay={'ㅅ':22,'ㅈ':28,'ㅊ':27}      # 엇갈려 지난 끝이 내미는 길이, 다리가 누울 수 있는 한도(도)
    # ───── 층 나누기
    RT={'R':1,'B':1,'U':1,'M':.95,'MU':.95,'RT':.9,'BT':.8,'MT':.78}      # 모임꼴마다 고리의 크기(R0의 몇 배)
    def pill(s): return max(.92*s.w,s.R*s.LL)      # 긴 고리의 반지름. 속이 막히지 않는 가장 작은 크기를 지킨다
    RC=1.15,.14      # 자리가 좁을 때 고리의 한도: 굵기의 몇 배 더하기 속공간의 몇 배
    def rad(s,w,ty='R',c=1e3): return min(s.R0*s.rk*s.RT[ty],s.RC[0]*w+s.RC[1]*c)
    def er(s,R): return min(R,s.E0)      # ㅂ의 귀와 ㅍ의 발치 고리. 몸이 좁아지지 않게 홀소리의 고리보다 작다
    def em(s,R,w): return min(R,1.22*w)      # ㅁ의 고리. 속이 막히지 않는 가장 작은 크기. 크면 왼 기둥이 솟은 ㅂ으로 읽힌다
    def lies(s,pos): return pos not in('R','RT','T2')      # 누운 ㅁ인가. 가의 ㄱ과 고의 ㄱ이 다르듯, 선 ㅁ은 고리가 왼쪽 위에, 누운 ㅁ은 지붕과 바닥이 반듯하게 왼쪽 옆에 있다
    def window(s,o):
        """ㅅㅈㅊ 앞의 고리는 다리가 비켜나는 만큼 내려와 어 머 버의 고리와 높이를 맞춘다"""
        j=last(o['l'])
        if j in 'ㅅㅈㅊ': y0,y1=o['c0'],o['c1']; h=y1-y0; return y0+h*.3,y1-(h*.2+o['th']+s.slit if j=='ㅊ' else o['th']+s.slit if j=='ㅈ' else 0)
        return super().window(o)
    def margins(s,l,ty,th):
        """선 ㅁ의 고리는 ㅎㅊ의 꼭지처럼 윗선 위로 솟는다. 몸의 윗변이 다른 닿자의 윗선에 가깝게 온다"""
        a,b=super().margins(l,ty,th); return (min(a,super().margins('ㅊ',ty,th)[0]) if last(l)=='ㅁ' and not s.lies(ty) else a),b*(.61 if ty=='B' else 1)      # ㅗ ㅛ ㅡ의 가로줄은 기둥의 발끝보다 70쯤 위에 놓는다
    def plan(s,l,v,t,f=1):
        vs=CV.get(v,v); hv=vs[0] if vs[0] in 'ㅗㅛㅜㅠㅡ' else ''; vv=vs[-1] if vs[-1] not in 'ㅗㅛㅜㅠㅡ' else ''; under=hv=='ㅜ' and vv in('ㅓ','ㅔ')
        ty=('RT' if t else 'R') if not hv else ('BT' if t else 'U' if hv in 'ㅜㅠ' else 'B') if not vv else ('MT' if t else 'MU' if hv=='ㅜ' else 'M')
        o=dict(l=l,v=v,t=t,hv=hv,vv=vv,ty=ty,under=under,open=last(l) in 'ㄱㅋㅅㅈㅊ' and l!='ㄲ'); w=s.th*f
        for s.rk in(1,.92,.84,.76):      # 자리가 모자라면 획보다 고리를 먼저 줄인다
            w=s.th*f
            for _ in range(40):
                if s.rows(o,w) and s.colsw(o,w): break
                w*=.975
            if w>.93*s.th*f: break
        o['th']=o['tv']=o['tc']=o['tf']=w; return o
    def hc(s,j,w,R,c,pos):
        """닿자의 높이. pos: 첫닿자는 모임꼴의 이름, T 받침, L 세 층 글자의 받침(고리를 줄인다). 겹닿자는 뒤에 2가 붙는다"""
        if j in DBL: return max(s.hc(a,w,R,c,pos+'2') for a in DBL[j])
        m=max; T=pos[0] in 'TLS'; L=pos[0]=='L'; E=s.er(R); M=s.em(R,w)
        return {'ㄱ':lambda:w+m(1.7*w,1.4*c),'ㄴ':lambda:w+m(1.7*w,1.2*c),'ㄷ':lambda:2*w+m(1.25*w,c),'ㄹ':lambda:3*w+m(2.3*w,1.15*c),
            'ㅁ':lambda:2*w+(m(2.05*w,1.1*c) if s.lies(pos) else 2*M+m(1.4*w,.8*c)),'ㅂ':lambda:2*w+m(1.2*w,.45*c)+m(2*E,.62*c),'ㅅ':lambda:w+(m(3*w,1.3*c) if L else 2*s.sr(R,pos)+m((2 if pos[0]=='S' else 2.6)*w,.72*c)),'ㅇ':lambda:2*w+m(1.3*w,1.12*c),
            'ㅈ':lambda:w+m(2.8*w,1.2*c),'ㅊ':lambda:2*R+w+m(3.1*w,.92*c),'ㅋ':lambda:m(4.2*w,2.4*w+1.5*c)+.35*c,'ㅌ':lambda:m(4.7*w,3*w+1.5*c)+.15*c,
            'ㅍ':lambda:2*w+2*E+m(1.25*w,.62*c),'ㅎ':lambda:2*R+2*w+s.g+m(1.25*w,.72*c)}[j]()
    def knot(s,o): return o['t']=='ㅆ' and (o['vv'] or o['hv']=='ㅡ') or o['t']=='ㅅ' and o['hv']=='ㅡ'      # 세 층 글자에서도 받침의 매듭을 지키는 자리(왔 됐 웠, 듯 뜻 릇)
    def sr(s,R,pos): return R*.92 if pos[0]=='S' else R      # 그 매듭의 고리
    def rows(s,o,w):
        H=s.H; W=s.W; pc=H/100; sl=s.slit; l,t,hv,ty,under=o['l'],o['t'],o['hv'],o['ty'],o['under']; e=last(l)
        mt,mb=s.margins(l,ty,100*w/H); mt*=pc; mb*=pc; A=H-mt-mb; tp='T' if not hv else 'S' if s.knot(o) else 'L'; o['tp']=tp
        def lay(c):
            R=s.rad(w,ty,c); m=min; r=dict(l=s.hc(l,w,R,c*({'RT':1.22,'MT':1.05}.get(ty,1)),ty),t=0,stub=0,g=0,g2=0,R=R); P=reachof(R)      # P: 줄 한가운데에서 고리 끝까지
            if t: r['t']=s.hc(t,w,R,c,tp)
            if hv and hv in 'ㅗㅛ':
                if e in 'ㄱㅋ' and l!='ㄲ' and l+hv!='ㅋㅛ': r['stub']=sl+m(.12*c,30); r['l']=max(r['l'],w+P+sl*.8-r['stub'])
                elif l in 'ㅅㅈㅊ':      # 다리 밑으로 들어가는 고리: 고리의 한가운데와 다리 사이를 잰다
                    b=W*(.3 if o['vv'] else .42); q=r['l']-w; y=q-2*R if l=='ㅊ' else q*b/(b+W*.13) if l=='ㅈ' else 0; h=b
                    if l=='ㅅ': h=s.foot('ㅅ',b,q-2.12*R); y=q-R; k=math.atan2(q-2.2*R,h); y=q-R-R/math.cos(k)
                    elif l=='ㅊ': h=s.foot('ㅊ',b*(.96 if o['vv'] else s.CL[0]),y,not o['vv'])
                    a=math.atan2(y,h); d=0 if hv=='ㅗ' else max(2*R+w+sl*.8,W*.36*(.7 if o['vv'] else 1))/2; r['stub']=max(sl+m(.12*c,30),P+(R+w+sl*.75)/math.cos(a)-R-w/2-(y+w/2)+d*math.tan(a))
                else: r['stub']=P+sl*.75
            elif hv and hv in 'ㅜㅠ':
                r['g']=sl+m(.25*c,40)
                if under: r['stub']=2*R+w+sl*1.5
                else: r['stub']=P if not t else P+sl*.8-(m(60,max(0,r['t']-2.2*w)) if t in('ㄴ',) else 0)
            elif hv: r['g']=sl+m(.36*c,100)
            if t: r['g2']=0 if hv and hv in 'ㅜㅠ' and not under else sl+m(.2*c,30) if hv else sl+m(.25*c,40)
            if under and t: r['g2']=0
            r['sum']=r['l']+r['t']+r['stub']+r['g']+r['g2']+(w if hv else 0); return r
        if lay(0)['sum']>A: return False
        a,b=0,H
        for _ in range(30):
            c=(a+b)/2
            if lay(c)['sum']>A: b=c
            else: a=c
        q=lay(a); y=s.Y0+H-mt; o['R']=q['R']; o['c']=a; o['c1']=y; y-=q['l']; o['c0']=y
        if hv:
            y-=q['stub'] if hv in 'ㅗㅛ' else q['g']; o['b1']=y; y-=w; o['b0']=y
            if hv in 'ㅜㅠ': y-=q['stub']; o['u0']=y
        if t: y-=q['g2']; o['f1']=y; o['f0']=y-q['t']
        return True
    # ───── 칸 나누기
    def colsw(s,o,w):
        W=s.W; X0=s.X0; u=W/100; fl=s.fill; l,t,hv,vv,ty=o['l'],o['t'],o['hv'],o['vv'],o['ty']; j=last(l); R=o['R']; P=reachof(R)+w/2; sl=s.slit
        ear=0 if first(l) not in 'ㅁㅂ' else 2*s.er(R) if first(l)=='ㅂ' else reachof(s.em(R,w)) if s.lies(ty) else 2*s.em(R,w)
        if vv:
            two=vv in 'ㅐㅒㅔㅖ'; inn=vv in 'ㅓㅕㅔㅖ'; d=(max(2.55*w,116) if vv in 'ㅐㅒ' else max(2.3*w,104)) if two else 0
            p2=X0+W-P if vv in 'ㅏㅑ' else X0+W*((.955 if two else .925)+.045*fl)-w/2; p1=p2-d
            g=max(sl,s.GAP*W*s.NEAR[j]*(.85 if two else 1)); into=0; win=None
            if inn and not o['under']:
                win=s.window(dict(o,th=w)) if not hv else None; n=2 if vv in 'ㅕㅖ' else 1; need=(2*R+w)*n+(sl*.4 if n==2 else 0)
                g=sl*1.47      # 고리와 첫닿자 사이는 획보다 넓게
                if win and win[1]-win[0]>=need-sl*.6: into={'ㄴ':s.NY,'ㄷ':.17,'ㄹ':.05}.get(j,0)*W if n==2 else {'ㄴ':.2,'ㄷ':.17,'ㄹ':.05,'ㅅ':.1 if l=='ㅅ' else .02,'ㅈ':.09,'ㅊ':.09}.get(j,0)*W
            lim=p1-w/2-(P-w/2 if inn and not o['under'] else 0)-g+into; left=LEFT[first(l)]*u*(1-fl)*(.7 if two else 1)+(2.5*u*(1-fl) if hv else 0); left=left*(.2 if ear else 1)
            o.update(p1=p1,p2=p2,s1=p1-w/2,s2=p2-w/2,two=two,xe=X0+W if vv in 'ㅏㅑ' else p2+w/2,win=win,into=into,cx0=X0+left,cx1=lim,hx0=X0,hx1=p1-w/2-sl*.9)
            wid=lim-X0-left
        else:
            q={'ㅅ':5,'ㅈ':5.5,'ㅊ':6,'ㅎ':7,'ㅍ':8}.get(j,11 if l not in DBL else 8)*(1-fl*.75); q+=(l in 'ㄹㅌ' and t=='ㄹ')*2-(hv=='ㅡ' and l in 'ㄱㄴㅋ')*1.8; a=q*u; b=q*u
            if ear: a*=.35 if l!='ㅁ' else .12
            o.update(cx0=X0+a,cx1=X0+W-b,hx0=X0,hx1=X0+W); wid=W-a-b
        need=self_need(l,w,R)
        if t:
            a={'ㅅ':7,'ㅈ':7,'ㅊ':7,'ㅎ':9,'ㄲ':8,'ㅆ':4,'ㄳ':7}.get(t,11 if t not in DBL else 7)*(1-fl*.55)
            if vv: x0=X0+(a+1)*u; x1=min(X0+W,o['p2']+w/2+({'ㅅ':5,'ㅈ':4,'ㅊ':4,'ㄴ':3,'ㅆ':6,'ㅄ':6,'ㄳ':6}.get(t,4 if t in 'ㄵㄶㄻㄼㄽㄾㄿㅀ' and vv in 'ㅏㅑ' else 0))*u*(1 if vv in 'ㅏㅑ' else .6))
            else: x0=X0+a*u; x1=X0+W-a*u+(1.5*u if t=='ㄴ' else 0)
            if t=='ㅁ': x0-=.55*a*u
            if t=='ㅇ' and vv: k=vv in 'ㅏㅑ'; x0+=(-1.6 if k else .9)*u; x1+=(2.6 if k else -.4)*u      # 둥근 만큼 ㅏ의 기둥 밖으로. 받침 ㅇ의 너비는 어디서나 580에서 700 사이
            if t=='ㄹ': x0+=3*u; x1-=3*u*(not vv)      # ㄹ이 둘이거나 고리가 겹치는 글자가 뭉치지 않게
            o.update(fx0=x0,fx1=x1)
        return wid>=need
    # ───── 그리기
    def set(s,w,R): s.w=w; s.R=R
    def draw(s,o):
        s.set(o['th'],o['R']); out=[]; l,t=o['l'],o['t']; C=(o['cx0'],o['c0'],o['cx1'],o['c1']); s.o=o
        out+=s.jamo(l,C,s.w,s.w,o['ty'])
        if o['hv']: out+=s.beam(o,C)
        if o['vv']: out+=s.stem(o,C)
        if t: out+=s.jamo(t,(o['fx0'],o['f0'],o['fx1'],o['f1']),s.w,s.w,o['tp'])
        return s.union([p for p in out if p.bounds])
    def alone(s,j,f=1):
        mx_,my=s.X0+s.W/2,s.Y0+s.H/2; w=s.th*f
        if j not in JUNG:
            s.set(w,s.rad(w)); s.o=None; W=s.W*(.84 if j=='ㅁ' else .8 if j not in DBL else .92); H=s.H*(.84 if j in 'ㅊㅎㅍ' else .7 if j=='ㅁ' else .74); return s.union(s.jamo(j,(mx_-W/2,my-H/2,mx_+W/2,my+H/2),w,w,'A'))
        o=s.plan('ㅇ',j,'',f); s.set(o['th'],o['R']); s.o=o; C=(o['cx0'],o['c0'],o['cx1'],o['c1']); p=s.union((s.beam(o,C) if o['hv'] else [])+(s.stem(o,C) if o['vv'] else [])); b=p.bounds
        return p.transform(1,0,0,1,mx_-(b[0]+b[2])/2,my-(b[1]+b[3])/2 if not o['vv'] else 0)
    def run(s,P):
        """한 줄. 고리에서 나온 줄이 위로 지난다. 집어 올린 고리(pin)로 들어온 줄은 나간 줄 밑으로 곧게 들어간다"""
        T,X=wires(P); return weave([(S,False) for S in T],X,s.w,s.g)
    def bar(s,x0,x1,y): return stroke(pts((x0,y),(x1,y)),s.w)
    def post(s,x,y0,y1): return stroke(pts((x,y0),(x,y1)),s.w)
    def hide(s,S,f):
        """처음과 끝이 가로줄 뒤에 숨는 줄. f는 가로줄에서 벗어난 거리"""
        T=Str(S); h=s.w/2+s.g; return rib(T,s.w,edges(T,0,1,s.w,f,h),edges(T,T.T,-1,s.w,f,h))
    # 홀자
    def beam(s,o,C):
        hv,vv,w,R=o['hv'],o['vv'],s.w,s.R; x0,x1=o['hx0'],o['hx1']; y=(o['b0']+o['b1'])/2; W=x1-x0
        if hv=='ㅡ': return [s.bar(x0,x1,y)]
        up=hv in 'ㅗㅛ'; e=last(o['l']); mid=(C[0]+C[2])/2 if vv else (x0+x1)/2
        if hv=='ㅗ' and e in 'ㄱㅋ' and o['l'] not in DBL: mid=C[0]+(C[2]-C[0])*(.44 if e=='ㄱ' else .36)
        if o['under']: mid=x0+(o['p1']-reachof(R)-R-x0)*.5+50; R*=.85      # ㅓ의 고리와 크기도 높이도 엇갈리게
        if hv=='ㅠ' and o['t']=='ㄹ': R*=.9
        n=1 if hv in 'ㅗㅜ' else 2; h=max(2*R+w+s.slit*.8,W*.36)/2; P=[(x0,y)]
        for x in ([mid] if n==1 else [mid-h,mid+h]): P+=pin((x,y),(1,0),(0,1 if up else -1),R)
        return s.run(P+[(x1,y)])
    def stem(s,o,C):
        vv,w,R=o['vv'],s.w,s.R; p1,p2=o['p1'],o['p2']; y1=s.Y0+s.H; y0=o['f1']+s.slit if o['t'] else s.Y0
        if vv=='ㅣ': return [s.post(p2,y0,y1)]
        if vv in 'ㅑㅕㅖ': R=s.R=min(R,(y1-y0-s.slit*1.3-2*w-20)/4)      # 고리 둘이 짧은 기둥에 다 들어가게
        K=s.R
        if o['under'] and o['t']=='ㅆ': R=s.R=R*s.WS      # 웠 뒀: 바로 밑에 ㅆ의 고리가 선다. ㅜ의 고리와 같은 크기로 줄여 사이를 연다
        q=s.arms(o,C,y0,y1); s.R=K
        if vv in 'ㅐㅒ': return s.twist(p1,p2,y0,y1,q)
        P=[(p1,y1)]; d=1 if vv in 'ㅏㅑ' else -1
        for y in q: P+=pin((p1,y),(0,-1),(d,0),R)
        return s.run(P+[(p1,y0)])+([s.post(p2,y0,y1)] if o['two'] else [])
    def arms(s,o,C,y0,y1):
        vv,w,R=o['vv'],s.w,s.R; n=1 if vv in 'ㅏㅐㅓㅔ' else 2; h=2*R+w; m=(y0+y1)/2
        if o['under']: return [o['b0']-s.slit*.7-h/2]
        if o['hv']: m=s.Y0+s.H*.73 if not o['t'] else min(max((C[1]+C[3])/2*.55+m*.45,s.Y0+s.H*.72),s.Y0+s.H*.75)      # 과 놔 와 화의 고리는 한 높이에
        elif vv in 'ㅓㅕㅔㅖ': m=m*.4+(C[1]+C[3])/2*.6
        d=0 if n==1 else max(h/2+s.slit*.5,(y1-y0)*.13)
        if o['into'] and o['win']: a,b=o['win']; lo,hi=a+h/2+d,b-h/2-d; m=min(max(m,lo),hi) if lo<=hi else (a+b)/2
        m=min(max(m,y0+h/2+d+8),y1-h/2-d-8); return [m] if n==1 else [m+d,m-d]
    def twist(s,x0,x1,y0,y1,q):
        """ㅐ: 두 줄이 한 번 꼬여 자리를 바꾼다"""
        d=x1-x0
        if len(q)>1:      # 받침이 높으면 두 꼬임이 한쪽으로 몰려 굽이를 쥐어짠다. 기둥 안에 고르게 나눠 놓는다
            t,b,m=y1-q[0]-d/2,q[-1]-d/2-y0,(q[0]-q[-1]-d)/2; e=(y1-y0-2*d)/4
            if min(t,b)<min(.9*e,m): z=m-b if b<m else t-m; q=[y1-d/2-e,y0+d/2+e] if e<=m else [y+z for y in q]
        A,B=[(x0,y1)],[(x1,y1)]; a,b=x0,x1; L=d*math.sqrt(2); k=math.tan(math.pi/8); u=min(L/2,y1-q[0]-d/2,q[-1]-d/2-y0); i=min(u,(q[0]-q[-1]-d)/2) if len(q)>1 else u; u=L-i if L-2*i<30 and L-i<=u else i
        for n,m in enumerate(q):      # 두 굽이가 맞닿는 S. ㅒ는 두 꼬임의 안쪽 굽이와 바깥 굽이를 저마다 같게 한다
            r=[(u if n==0 else i)/k,(u if n==len(q)-1 else i)/k]
            for l,p,z in((A,a,b),(B,b,a)): l+=[(p,m+d/2,'b',r[0]),(z,m-d/2,'b',r[1])]
            a,b=b,a
        A.append((a,y0)); B.append((b,y0)); P=[(thread(L)[0],False) for L in(A,B)]; T=[Str(p[0]) for p in P]; c=(x0+x1)/2
        return weave(P,[((i%2,T[i%2].find((c,m))),(1-i%2,T[1-i%2].find((c,m)))) for i,m in enumerate(q)],s.w,s.g)
    # ───── 닿자
    def I(s,b): h=s.w/2; return b[0]+h,b[1]+h,b[2]-h,b[3]-h
    def jg(s,b,tv,th,pos,loop=False,path=False):
        w=s.w; x0,y0,x1,y1=s.I(b); x0-=w/2; W,H=x1-x0,y1-y0; k={'R':.52,'RT':.4,'R2':s.GG[0],'RT2':s.GG[1]}.get(pos,0); c,R=loop or(0,s.R)      # c: 가로줄에서 긴 고리 한가운데까지, R: 그 반지름
        if loop and k:      # ㅋ: 고리까지는 곧게 내려와 코 큐와 똑같이 엇갈리고, 고리를 지나서 크게 휘어 왼쪽으로 흐른다
            z=y1-c-R*(OFF+.36)-s.KZ; h=z-b[1]; a=math.radians(s.KA[pos[:2]=='RT']+max(0,(x1-x0)/w-8.5)*1.6); r2=max(1.3*w,h*s.KR/math.sin(a)); K=(x1,z-r2*math.tan(a/2)); f=b[1]+w/2*math.sin(a); F=(K[0]-(K[1]-f)*math.tan(a),f)
            P=[(x0,y1),(x1,y1,'b',min(s.B*1.1,H*.62,W*.5,c-OFF*R-1.15*w))]+pull((x1,y1-c),(0,-1),(-1,0),R,(x1-x0)*s.long(s.KK,pos))+[(*K,'b',r2),F]; return P if path else s.run(P)
        if not k: r=min(s.B*1.15,H*.62,W*.45); P=[(x0,y1),(x1,y1,'b',min(r,c-OFF*R-1.15*w) if loop else r),(x1,b[1])]; u=(0,-1); m=(x1,y1-c)
        else:
            dx=min(W*k,H*.62); r=min(s.B*.86,H*.4,W*(s.GG[2] if pos[-1:]=='2' else .42))
            a=math.atan2(dx,H); d=math.pi/2+a; F=(x1-dx,b[1]+w/2*math.sin(a)); X=x1+r*(math.tan(d/2)-1)
            for _ in range(5): a=math.atan2(X-F[0],y1-F[1]); d=math.pi/2+a; X=x1+r*(math.tan(d/2)-1)
            P=[(x0,y1),(X,y1,'b',r),F]; u=unit(sub(F,(X,y1))); m=add((X,y1),u,c/-u[1])
        if loop:
            P=P[:-1]+pull(m,u,(-1,0),R,(m[0]-x0)*s.long(s.KK,pos))+P[-1:]
        return P if path else s.run(P)
    def jk(s,b,tv,th,pos):
        """ㅋ: 다리에서 긴 고리를 뽑는다. ㅗㅛ의 고리가 밑에서 올라오면 그 위에 앉고, 자리가 모자라면 곧은 줄이 다리 뒤로 들어간다"""
        w=s.w; q=s.pill(); y1=b[3]-w/2; o=s.o; up=o and pos[:1] in 'BM' and o['hv'] and o['hv'] in 'ㅗㅛ'; top=(o['b0']+o['b1'])/2+reachof(s.R)+w/2 if up else 0
        lo=w+s.slit*.95+q; hi=y1-top-s.slit*.8-w/2-q if up else y1-b[1]-q-w*1.15; c=min(max(lo,(y1-b[1])*(.5 if pos[:1]!='R' else .53)),hi)
        if lo<=hi: return s.jg(b,tv,th,pos,(c,q))
        S,_=thread(s.jg(b,tv,th,pos,path=True)); T=Str(S); y=y1-max(1.75*w,(y1-b[1])*.5) if not up else max(y1-(y1-b[1])*.5,min(y1-1.7*w,(y1+top)/2)); p=min((T.at(T.T*k/60) for k in range(24,61)),key=lambda q:abs(q[0][1]-y))[0]; M=Str([seg((b[0]+(p[0]-b[0])*.06,y),(p[0],y))])
        return [rib(T,w),rib(M,w,None,edges(M,M.T,-1,w,near(T,T.find(p)),w/2+s.g))]
    def jn(s,b,tv,th,pos): x0,y0,x1,y1=s.I(b); return s.run([(x0,b[3]),(x0,y0,'b',min(s.B*1.15,(y1-y0)*.8,(x1-x0)*.5)),(b[2],y0)])
    def jd(s,b,tv,th,pos,loop=False):
        x0,y0,x1,y1=s.I(b); r=min(s.B,(y1-y0)/2,(x1-x0)*.5); m=(y0+y1)/2; P=[(b[2]-(x1-x0)*.03,y1),(x0,y1,'b',r)]
        if loop:
            q=s.pill(); r2=min(r,(y1-y0)/2-OFF*q-1.2*s.w); P[-1]=(x0,y1,'b',r2)
            return s.run(P+pull((x0,m),(0,-1),(1,0),q,(x1-x0)*s.long(s.TT,pos))+[(x0,y0,'b',r2),(b[2],y0)])
        return s.run(P+[(x0,y0,'b',r),(b[2],y0)])
    def jt(s,b,tv,th,pos):
        if b[3]-b[1]>=2*s.pill()+3*s.w+1.9*s.slit: return s.jd(b,tv,th,pos,True)      # 높이가 되면 긴 고리, 낮으면 곧은 줄
        x0,y0,x1,y1=s.I(b); m=(y0+y1)/2; r=min(s.B,(y1-y0)/2,(x1-x0)*.5); S,_=thread([(b[2]-(x1-x0)*.03,y1),(x0,y1,'b',r),(x0,y0,'b',r),(b[2],y0)]); T=Str(S); M=Str([seg((x0,m),(b[2]-(x1-x0)*.06,m))])
        return [rib(T,s.w),rib(M,s.w,edges(M,0,1,s.w,near(T,T.find((x0,m))),s.w/2+s.g*1.3))]
    def jr(s,b,tv,th,pos): x0,y0,x1,y1=s.I(b); m=(y0+y1)/2; r=min(s.B,(y1-y0)/4,(x1-x0)*.5); return s.run([(b[0],y1),(x1,y1,'b',r),(x1,m,'b',r),(x0,m,'b',r),(x0,y0,'b',r),(b[2],y0)])
    def jm(s,b,tv,th,pos):
        x0,y0,x1,y1=s.I(b); w=s.w; R=min(s.em(s.R,w),max(1.12*w,(x1-x0)*.17))
        if s.lies(pos):
            x0+=reachof(R); m=(y0+y1)/2; r=min(1.3*w,(y1-y0)*.36); P=[(x1,m),(x1,y1,'b',r),(x0,y1,'b',r)]+pin((x0,m),(0,-1),(-1,0),R)+[(x0,y0,'b',r),(x1,y0,'b',r),(x1,m)]
            (A,B),X=wires(P); k=length(B); return weave([(B+A,False)],[((0,a+k*(i==0)),(0,b+k*(j==0))) for (i,a),(j,b) in X],w,s.g)      # 이은 데는 오른 기둥 한가운데
        x0+=2*R; y1-=2*R; r=min(1.6*w,(y1-y0)*.36,(x1-x0)*.36); m=(y0+y1)/2; S,X=thread([(x1,m),(x1,y1,'b',r),(x0,y1,'o',R),(x0,y0,'b',r),(x1,y0,'b',r),(x1,m)]); return weave([(S,True)],[((0,X[0][0]),(0,X[0][1]))],s.w,s.g)
    def ub(s,x0,y0,x1,y1,R,X):
        """ㅂㅃ의 몸: 가로대가 오른쪽에서 와서 왼쪽 위로 긴 고리를 짓고 왼 기둥으로 내려간다. X는 가로대 뒤로 지나는 기둥들"""
        w=s.w; H=y1-y0; lo=max(2.2*w,min(H-2*R,H*.44)); m=y0+lo; top=max(y1-R,m+R); e=w/2+s.ex
        S=[seg((x1+e,m),(x0-R,m))]+arcs(x0-R,m+R,R,270,180)+([seg((x0-2*R,m+R),(x0-2*R,top))] if top>m+R+.1 else [])+arcs(x0-R,top,R,180,0); return S,m,top,lo,e
    def jb(s,b,tv,th,pos):
        x0,y0,x1,y1=s.I(b); R=s.er(s.R); x0+=2*R; x1-=s.ex; S,m,top,lo,e=s.ub(x0,y0,x1,y1,R,0); l=length(S); r=min(s.B,lo-s.w/2-s.g,(x1-x0)*.5); Z,_=thread([(x0,top),(x0,y0,'b',r),(x1,y0,'b',r),(x1,b[3])]); T=l+length(Z)
        return weave([(S+Z,False)],[((0,x1+e-x0),(0,l+top-m)),((0,T-(b[3]-m)),(0,e))],s.w,s.g)
    def bb(s,b,tv,th,pos):
        """ㅃ: 가로대 하나가 뒤 ㅂ에서 나와 기둥들 앞을 지나 앞 ㅂ의 고리로 이어진다"""
        x0,y0,x1,y1=s.I(b); w=s.w; R=min(s.er(s.R),max(1.1*w,(x1-x0)*.1)); x0+=2*R; x1-=s.ex; S,m,top,lo,e=s.ub(x0,y0,x1,y1,R,0); q=w+max(1.1*w,52); u=(x1-x0-q)/2; r=min(s.B,lo-w/2-s.g,u/2); a,c=x0+u,x0+u+q; l=length(S)
        Z,_=thread([(x0,top),(x0,y0,'b',r),(a,y0,'b',r),(a,b[3])]); Y,_=thread([(c,b[3]),(c,y0,'b',r),(x1,y0,'b',r),(x1,b[3])]); n=l+length(Z); k=length(Y)
        return weave([(S+Z,False),(Y,False)],[((0,x1+e-x0),(0,l+top-m)),((0,n-(b[3]-m)),(0,x1+e-a)),((0,x1+e-c),(1,b[3]-m)),((1,k-(b[3]-m)),(0,e))],w,s.g)
    def double(s,j,b,tv,th,pos): return s.bb(b,tv,th,pos) if j=='ㅃ' else super().double(j,b,tv,th,pos)
    def apex(s,xl,xr,y0,y1,R):
        """고리 꼭대기가 y1에 닿는 매듭의 엇갈림 자리"""
        c=(xl+xr)/2; a,b=y0+4,y1-2*R; h=(xr-xl)/2
        for _ in range(24):
            y=(a+b)/2; z=math.hypot(h,y-y0)/h*R+R+y
            if z>y1: b=y
            else: a=y
        return c,(a+b)/2
    def peak(s,x0,x1,y0,y1,r):
        """고리 없이 굽은 꼭대기. 굽은 줄이 y1에 닿는다"""
        c=(x0+x1)/2; h=(x1-x0)/2; y=y1
        for _ in range(12): a=math.atan2(y-y0,h); y=y1+r*(1/math.cos(a)-1)
        return (c,y,'b',r)
    def dip(s,x0,x1,y0,y1,r):
        """ㅆ 가운데 굽은 골. 굽은 줄이 y0에 닿는다"""
        c=(x0+x1)/2; h=(x1-x0)/2; y=y0
        for _ in range(12): a=math.atan2(y1-y,h); y=y0-r*(1/math.cos(a)-1)
        return (c,y,'b',r)
    def foot(s,j,h,v,wide=False): return min(h,v/math.tan(math.radians(s.CL[1] if wide else s.lay[j])))      # 다리가 너무 누우면 발을 모은다
    def js(s,b,tv,th,pos):
        x0,y0,x1,y1=s.I(b); c=(x0+x1)/2
        if pos[:1]=='L': return s.run([(x0,y0),s.peak(x0,x1,y0,y1,s.R*.8),(x1,y0)])
        R=s.sr(s.R,pos); h=s.foot('ㅅ',(x1-x0)/2,y1-y0-2*R*1.06); X=s.apex(c-h,c+h,y0,y1,R); return s.run([(c-h,y0),(*X,'o',R),(c+h,y0)])
    def jj(s,b,tv,th,pos):
        """ㅈ: 갈고리 둘이 엇갈린다"""
        x0,y0,x1,y1=s.I(b); w=s.w; c=(x0+x1)/2; i=(x1-x0)*.02; e=min(max(1.5*w,(x1-x0)*.13),(x1-x0)*.2); h=(x1-x0)/2-i
        if not(s.o and s.o['hv']=='ㅛ' and pos[:1] not in 'TL'): h=min(h,max(1.6*w,s.foot('ㅈ',1e4,y1-y0)-e))      # ㅛ의 고리 둘 위에서는 지붕처럼 넓게 덮는다
        y=y0+(y1-y0)*h/(h+e)
        P=[(thread([(p,y1),(c-d*e,y1,'b',s.R),(c+d*h,y0)])[0],False) for d,p in((1,b[0]),(-1,b[2]))]; T=[Str(p[0]) for p in P]; return weave(P,[((1,T[1].find((c,y))),(0,T[0].find((c,y))))],w,s.g)
    def dome(s,c,y): return s.hide(arcs(c,y+s.R,s.R,270,-90),lambda p:p[1]-y)      # 가로줄 뒤에서 솟은 고리. y는 가로줄의 한가운데
    WS=.85; NY=.1      # 웠 뒀의 ㅓ 고리(ㅜ의 고리와 같게), 녀의 ㄴ이 고리 밑으로 들어가는 몫
    CR=.88,.82; CL=1.06,20,34      # ㅗ ㅜ ㅡ 위의 ㅊ: 지붕의 몫(ㅗ ㅛ, ㅜ ㅠ ㅡ), 다리의 너비와 눕는 한도(도)와 아래 가로줄까지의 사이
    def jch(s,b,tv,th,pos):
        """ㅊ: ㅗ ㅜ ㅡ 위에서는 지붕을 좁히고 다리를 지붕보다 넓게 벌려 산처럼 선다. 지붕이 넓고 그릇이 오므라진 ㅎ과 갈린다"""
        x0,y0,x1,y1=s.I(b); c=(x0+x1)/2; y=y1-2*s.R; m=pos in('B','U','BT'); low=m and s.o['hv'] not in 'ㅗㅛ'; k=s.CR[low] if m else 1
        if low and s.o['t']: y0-=max(0,b[1]-s.o['b1']-s.CL[2])
        o=[s.bar(c-(b[2]-b[0])/2*k,c+(b[2]-b[0])/2*k,y),s.dome(c,y)]; h=s.foot('ㅊ',(x1-x0)*(s.CL[0]/2 if m else .48),y-y0,m)
        a=math.atan2(y-y0,h)
        for _ in range(8): z=max(0,((s.g+s.w/math.sin(a))*math.tan(a))/2-s.w/2-s.g); a=math.atan2(y+z-y0,h)      # 두 다리가 갈라지는 자리를 가로줄 뒤로 올린다
        for d in(-1,1): T=Str([seg((c,y+z),(c+d*h,y0))]); o.append(rib(T,s.w,edges(T,0,1,s.w,lambda p:y-p[1],s.w/2+s.g)))
        return o
    def jo(s,b,tv,th,pos):
        """ㅇ: 자리가 낮아지면 높이만 누른다. 너비는 첫닿자 604(겹홀소리 520), 받침 588 아래로 줄지 않는다. 좁은 칸에서는 너비의 1.44배보다 길어지지 않아 ㅎ과 갈린다"""
        x0,y0,x1,y1=s.I(b); a,z=(x1-x0)/2,(y1-y0)/2; z=min(z,a*1.44) if pos in('R','RT') else z; return [stroke(oval((x0+x1)/2,(y0+y1)/2,min(a,max(z*2.15,((588 if pos[0] in 'TLS' else 520 if pos[0]=='M' else 604)-s.w)/2)),z),s.w,closed=True,ang=91)]
    def jh(s,b,tv,th,pos):
        """ㅎ: 꼭지 고리와 동그라미가 한 줄이고, 그 엇갈림 앞을 가로줄이 지난다"""
        x0,y0,x1,y1=s.I(b); c=(x0+x1)/2; y=y1-2*s.R; h=s.w/2+s.g; p,q=0,y-y0
        for _ in range(14):      # 가로줄 밑에서 나오는 동그라미의 기울기가 42도는 되게 머리를 줄 뒤로 올린다
            d=(p+q)/2; ry=(y+d-y0)/2; rx=min((x1-x0)/2*.96,ry*3.6); T=Str(oval(c,y0+ry,rx,ry)); u=T.at(T.find((c-rx*.75,y-h)))[1]
            l=min((T.T*.25*k/40 for k in range(41)),key=lambda l:abs(T.at(l)[0][1]-(y-h))); u=T.at(l)[1]
            if abs(math.degrees(math.atan2(u[1],-u[0])))<42: p=d
            else: q=d
        return [s.bar(b[0],b[2],y),s.dome(c,y),s.hide(T.S,lambda p:y-p[1])]
    def jp(s,b,tv,th,pos):
        """ㅍ: 발치에 고리 둘을 지은 그릇이 곧은 지붕 줄 뒤에 선다. 지붕 위로 고리가 솟으면 작은 크기에서 ㅂ으로 읽힌다"""
        x0,y0,x1,y1=s.I(b); w=s.w; W=x1-x0; R=max(1.02*w,min(s.er(s.R),(W-5.1*w)/4))
        if pos[-1:]=='2' or W<4*R+2.6*w or y1-y0<2*R+1.8*w: return [s.bar(b[0],b[2],y1),s.bar(b[0]+W*.03,b[2]-W*.03,y0)]+[s.post(x,y0+w/2+s.g,y1-w/2-s.g) for x in(x0+W*.24,x1-W*.24)]
        a,z=x0+2*R,x1-2*R; y=y0+2*R; S,X=thread([(a,y1),(a,y,'o',R),(z,y,'o',R),(z,y1)]); e=length(S)-w/2-s.g; T=Str(S).part(w/2+s.g,e); k=w/2+s.g; return weave([(T,False)],[((0,X[0][1]-k),(0,X[0][0]-k)),((0,X[1][0]-k),(0,X[1][1]-k))],w,s.g)+[s.bar(b[0],b[2],y1)]
    def ss(s,j,b,tv,th,pos):
        x0,y0,x1,y1=s.I(b); w,R=s.w,s.sr(s.R,pos); m=(x0+x1)/2
        if j=='ㅆ':
            q=min(R*.75,(x1-x0)*.08); a,z=m-q*.6,m+q*.6
            if pos[:1]=='L': r=R*.8; X=s.peak(x0,a,y0,y1,r); Y=s.peak(z,x1,y0,y1,r); return s.run([(x0,y0),X,s.dip(X[0],Y[0],y0,X[1],q),Y,(x1,y0)])
            R=min(R,((z+x1-x0-a)/2-w-s.slit*.55)/2); X=s.apex(x0,a,y0,y1,R); Y=s.apex(z,x1,y0,y1,R); return s.run([(x0,y0),(*X,'o',R),s.dip(X[0],Y[0],y0,X[1],q),(*Y,'o',R),(x1,y0)])
        c1,c2=(x0+m)/2,(m+x1)/2; e=(m-x0)*.2; i=(x1-x0)*.01
        A,_=thread([(b[0],y1),(c1-e,y1,'b',R*.9),s.dip(c1-e,c2+e,y0,y1,R*.6),(c2+e,y1,'b',R*.9),(b[2],y1)]); B,_=thread([(x0+i,y0),(c1+e,y1,'b',R*.9),(c2-e,y1,'b',R*.9),(x1-i,y0)])
        return s.mesh(A,B,1)      # ㅈ처럼 왼쪽 위에서 내려오는 줄이 위
    def mesh(s,A,B,f=0):
        """두 길이 엇갈리는 곳을 찾아 번갈아 위아래로. f가 1이면 첫 자리에서 A가 위"""
        ta,tb=Str(A),Str(B); n=60; P=[ta.at(ta.T*i/n)[0] for i in range(n+1)]; Q=[tb.at(tb.T*i/n)[0] for i in range(n+1)]; X=[]
        for i in range(n):
            for k in range(n):
                a,b,c,d=P[i],P[i+1],Q[k],Q[k+1]
                if max(a[0],b[0])<min(c[0],d[0]) or max(c[0],d[0])<min(a[0],b[0]) or max(a[1],b[1])<min(c[1],d[1]) or max(c[1],d[1])<min(a[1],b[1]): continue
                r,q=sub(b,a),sub(d,c); z=cr(r,q)
                if abs(z)<1e-9: continue
                t=cr(sub(c,a),q)/z; v=cr(sub(c,a),r)/z
                if 0<=t<1 and 0<=v<1: X.append((ta.T*(i+t)/n,tb.T*(k+v)/n))
        return weave([(A,False),(B,False)],[((0,a),(1,b)) if (i+f)%2==0 else ((1,b),(0,a)) for i,(a,b) in enumerate(sorted(X))],s.w,s.g)
    def split(s,j,b,tv,pos=''):
        x0,y0,x1,y1=b; g=s.slit*1.1; a,c=DBL[j]; wd={'ㄱ':1,'ㄴ':1,'ㄷ':1,'ㄹ':1.05,'ㅁ':1.26,'ㅂ':1.28,'ㅅ':1.12,'ㅈ':1.12,'ㅌ':1.08,'ㅍ':1.1,'ㅎ':1.12}; k=wd[a]/(wd[a]+wd[c]); m=x0+(x1-x0-g)*k; return m,m+g
def self_need(j,w,R):
    n={'ㄱ':3,'ㄴ':3,'ㄷ':3,'ㄹ':3.2,'ㅁ':5.6,'ㅂ':5.8,'ㅅ':4.4,'ㅇ':3.6,'ㅈ':4.6,'ㅊ':4.6,'ㅋ':4.6,'ㅌ':4.6,'ㅍ':4.6,'ㅎ':4.4}; return w*sum(n[c] for c in DBL.get(j,j))*(.93 if j in DBL else 1)
# ───── 로마자
def crossings(T):
    """줄 목록에서 엇갈리는 자리 모두 [(i,l),(j,m)] (i<j이거나 같은 줄이면 l<m)"""
    N=[max(8,int(t.T/9)) for t in T]; P=[[t.at(t.T*k/n)[0] for k in range(n+1)] for t,n in zip(T,N)]; o=[]
    for i in range(len(T)):
        for j in range(i,len(T)):
            for a in range(N[i]):
                p,q=P[i][a],P[i][a+1]
                for b in range(a+2 if i==j else 0,N[j]):
                    r,s=P[j][b],P[j][b+1]
                    if max(p[0],q[0])<min(r[0],s[0]) or max(r[0],s[0])<min(p[0],q[0]) or max(p[1],q[1])<min(r[1],s[1]) or max(r[1],s[1])<min(p[1],q[1]): continue
                    if i==j and T[i].cl and a==0 and b==N[j]-1: continue
                    u,v=sub(q,p),sub(s,r); z=cr(u,v)
                    if abs(z)<1e-6: continue
                    t=cr(sub(r,p),v)/z; k=cr(sub(r,p),u)/z
                    if 0<=t<1 and 0<=k<1: o.append(((i,T[i].T*(a+t)/N[i]),(j,T[j].T*(b+k)/N[j])))
    return o
def knit(s,*Ls,flip=(),tuck=(),alt=False,show=False):
    """줄 여럿을 엮는다. 줄은 thread()의 꺾은선(pin도 된다)이거나 ('S', 길, 닫혔나) 또는 ('C', 닫힌 꺾은선). 나중에 그은 줄이 위.
    flip: 뒤집을 엇갈림의 차례(아래에서 위로, 왼쪽에서 오른쪽으로). tuck: (줄, 끝(0|1), 위 줄) 그 끝이 위 줄 뒤에 숨는다. alt: 줄 하나가 저와 엇갈릴 때 위아래를 번갈아"""
    T=[]; X=[]; ix=[]; q=s.qx
    if q!=1: Ls=[(P[0],[tuple((x*q,y) for x,y in c) for c in P[1]],P[2]) if P[0]=='S' else ('C',[(p[0]*q,*p[1:]) for p in P[1]]) if P[0]=='C' else [(p[0],(p[1][0]*q,p[1][1]),*p[2:5],*[l*q for l in p[5:]]) if p[0] in('pin','pull') else (p[0]*q,*p[1:]) for p in P] for P in Ls]      # 단위 글자의 좁은 낱자: 줄 굵기와 고리는 두고 뼈대의 가로만 줄인다
    for P in Ls:
        ix.append(len(T))
        if P[0]=='S': T.append(Str(P[1],P[2])); continue
        if P[0]=='C': S,_=thread(P[1]); T.append(Str(S,True)); continue
        n=len(T); S,x=wires(P); T+=[Str(q) for q in S]; X+=[((i+n,a),(j+n,b)) for (i,a),(j,b) in x]
    known=[T[a[0]].at(a[1])[0] for a,b in X]; K=[]
    for i,e,j in tuck:      # 위 줄을 (번호,)로 적으면 나뉜 줄 가운데 그 차례의 것
        i=ix[i]; j=ix[j] if isinstance(j,int) else j[0]; t=T[i]; l=t.T if e else 0; p=t.at(l)[0]
        if i!=j: m=T[j].find(p)
        else: m=min((t.T*k/160 for k in range(161) if abs(t.T*k/160-l)>150),key=lambda m:math.dist(t.at(m)[0],p))
        K.append(((i,l),(j,m))); known.append(p)
    C=[c for c in crossings(T) if all(math.dist(T[c[0][0]].at(c[0][1])[0],k)>34 for k in known)]
    C.sort(key=lambda c:(round(T[c[0][0]].at(c[0][1])[0][1]/20),T[c[0][0]].at(c[0][1])[0][0]))
    if alt: q=sorted((e[1],i,b) for i,c in enumerate(C) for b,e in enumerate(c)); z={(i,b):k%2 for k,(_,i,b) in enumerate(q)}; C=[c if z[i,1] else c[::-1] for i,c in enumerate(C)]
    if show: print([tuple(round(v) for v in T[c[0][0]].at(c[0][1])[0]) for c in C])
    X+=[(b,a) if i in flip else (a,b) for i,(a,b) in enumerate(C)]+K
    return s.union([p for p in weave([(t.S,t.cl) for t in T],X,s.w,s.g) if p.bounds])
def waist(a,y,c,R,left,h):
    """a에서 와서 허리에서 고리를 짓고 c로 나가는 엇갈림 자리. 고리의 왼쪽 가장자리가 left에 온다"""
    lo,hi=left,left+400
    for _ in range(30):
        x=(lo+hi)/2; p=(x,y); u,v=unit(sub(p,a)),unit(sub(c,p)); t=R/math.tan(math.acos(max(-1,min(1,-dt(u,v))))/2); q=-1 if cr(u,v)>0 else 1; e=p[0]+u[0]*t-u[1]*q*R-R-h
        if e<left: lo=x
        else: hi=x
    return (x,y,'o',R)
def crown(a,x,c,R,top,h):
    """a에서 곧게 올라와 x에서 고리를 짓고 c로 나가는 엇갈림 자리. 고리의 맨 위가 top에 온다"""
    lo,hi=top-6*R,top
    for _ in range(30):
        y=(lo+hi)/2; p=(x,y); u,v=unit(sub(p,a)),unit(sub(c,p)); t=R/math.tan(math.acos(max(-1,min(1,-dt(u,v))))/2); q=-1 if cr(u,v)>0 else 1
        if p[1]+u[1]*t+u[0]*q*R+R+h>top: hi=y
        else: lo=y
    return (x,y,'o',R)
def spiral(P,n,p,r,start=0):
    """여러모꼴 P(반시계)를 바깥에서 안으로 감는 줄. 한 바퀴에 p씩 들어간다. n은 꺾는 횟수. 볼록한 귀는 감을수록 작게, 오목한 귀는 크게 휜다"""
    m=len(P); E=[]; q=lambda j:(P[j%m][2] if len(P[j%m])>2 else r)+(-1 if cr(sub(P[j%m],P[j%m-1]),sub(P[(j+1)%m],P[j%m]))>0 else 1)*p*(j//m)
    for j in range(n+2): a,b=P[(j+start)%m],P[(j+start+1)%m]; u=unit(sub(b,a)); d=p*(j//m); E.append((add(a,(-u[1],u[0]),d),u))
    return [E[0][0]]+[(*meet(E[j][0],E[j][1],E[j+1][0],E[j+1][1]),'b',max(26,q(j+1+start))) for j in range(n)]
def turned(p,a=0,b=0): return p.transform(-1,0,0,-1,a,b)
def flipped(p,a=0): return p.transform(-1,0,0,1,a,0)
LOOP=70,62      # 고리의 크기: 대문자, 소문자
def forms(s,ext=False):
    """로마자와 부호. s.th로 굵기를 정한다. ext이면 따로 엮어야 하는 나머지 글자까지"""
    w=s.w=s.th; h=w/2; R,r=(max(w*.9,z*s.qx**.42) for z in LOOP); s.R=R; k=lambda *a,**b:knit(s,*a,**b); G={}; Q={}
    def K(c,*a,**b): Q[c]=(a,b); G[c]=k(*a,**b)
    T,B,To,Bo=CAP-h,h,CAP-h+10,h-10; X,Xo=XH-h,XH-h+10; e=h+s.ex; pq=min(62,max(44,w*.91)); rE=150 if w<50 else max(40,CAP-350-2.41*pq-1.7*w-s.g); A_=750; D_=-200+h; up,dn,rt,lf=(0,1),(0,-1),(1,0),(-1,0)
    apex=lambda x0,x1,y0,y1,R:(*s.apex(x0,x1,y0,y1,R),'o',R)      # 고리 꼭대기
    nadir=lambda x0,x1,y0,y1,R:(s.apex(x0,x1,-y1,-y0,R)[0],-s.apex(x0,x1,-y1,-y0,R)[1],'o',R)      # 뒤집힌 고리
    peak=lambda x0,x1,y0,y1,r:s.peak(x0,x1,y0,y1,r); dip=lambda x0,x1,y0,y1,r:s.dip(x0,x1,y0,y1,r)
    ring=lambda x0,y0,x1,y1:('S',oval((x0+x1)/2,(y0+y1)/2,(x1-x0)/2,(y1-y0)/2),True)
    # ── 대문자
    a=apex(0,560,0,CAP-h+6,R); t=(200-0)/(a[1]-0); xl,xr=a[0]*t,560-(560-a[0])*t; K('A',[(0,0),a,(560,0)],[(xl,200),(xr+e*1.1,200)],tuck=[(1,0,0)])
    l0=h+s.g+10; K('B',[(0,0),(0,T,'b',80),(400,T,'b',140),(400,462,'b',125),waist((400,462),356,(440,232),60,l0,h),(440,232,'b',110),(440,B,'b',140),(0,B)],tuck=[(0,1,0)])
    K('C',[(470,To),(0,To,'b',240),(0,Bo,'b',240),(480,Bo)])
    K('D',[(0,0),(0,T,'b',80),(500,T,'b',250),(500,B,'b',250),(0,B)],tuck=[(0,1,0)])
    K('E',[(430,T),(0,T,'b',rE)]+pull((0,350),dn,rt,pq,350)+[(0,B,'b',rE),(440,B)])
    K('F',[(430,T),(0,T,'b',rE)]+pull((0,350),dn,rt,pq,340)+[(0,0)])
    K('G',[(470,To),(0,To,'b',240),(0,Bo,'b',240),(500,Bo,'b',230),(500,320,'b',70),(270,320)])
    K('H',[(0,0),(0,CAP)],[(500,0),(500,CAP)],[(0,350),(500+e,350)],tuck=[(2,0,0)])
    K('I',[(0,0),(0,CAP)])
    K('J',[(300,CAP),(300,Bo,'b',170),(-10,Bo)])
    K('K',[(0,0),(0,CAP)],[(440,CAP-12),waist((440,CAP-12),364,(462,12),R,-h-14,h),(462,12)])      # 고리가 기둥 앞을 지나며 기둥을 붙든다
    K('L',[(0,CAP),(0,B,'b',190),(430,B)])
    K('O',ring(0,Bo,540,To))
    K('P',[(0,0),(0,T,'b',80),(440,T,'b',190),(440,296,'b',190),(-e,296)])
    K('Q',ring(0,Bo,540,To),[(310,196),(580,-74)])
    K('R',[(0,0),(0,T,'b',80),(420,T,'b',160),(420,440,'b',130),waist((420,440),336,(480,12),64,l0,h),(480,12)])
    K('S',[(430,To),(0,To,'b',170),(0,350,'b',170),(450,350,'b',170),(450,Bo,'b',170),(0,Bo)])
    K('T',[(0,T),(520,T)],[(260,0),(260,T)],tuck=[(1,1,0)])
    K('U',[(0,CAP),(0,Bo,'b',240),(480,Bo,'b',240),(480,CAP)])
    # 꼭대기는 고리, 골은 굽이. V v에 고리를 달면 Y y로 읽힌다. W w는 가운데 꼭대기에 고리 하나를 두 팔 사이로 넣는다
    def sag(a,p,c,y,r):
        """a에서 내려와 p에서 굽고 c로 오르는 골. 굽은 줄의 맨 아래가 y에 닿는다"""
        lo,hi=y-3*r,y+r
        for _ in range(26):
            m=(lo+hi)/2; u,v=unit(sub((p,m),a)),unit(sub(c,(p,m))); q=1/math.cos(math.acos(max(-1,min(1,dt(u,v))))/2); n=unit(sub(v,u)); z=m+n[1]*r*q-r
            if z>y: hi=m
            else: lo=m
        return (p,(lo+hi)/2,'b',r)
    K('V',[(0,CAP),sag((0,CAP),270,(540,CAP),Bo,48),(540,CAP)])
    a=apex(170,530,B,545,R); K('W',[(0,CAP),sag((0,CAP),180,a,Bo,40),a,sag(a,520,(700,CAP),Bo,40),(700,CAP)])
    K('X',[(0,12),(490,CAP-12)],[(0,CAP-12),(490,12)])
    K('Y',[(520,CAP-12),(260,340,'b',90),(260,0)],[(0,CAP-12),(262,328)],tuck=[(1,1,0)])
    K('Z',[(10,T),(470,T,'b',80),(0,B,'b',80),(480,B)])
    cw=lambda a,x,c:(x,crown((a[0]*s.qx,a[1]),x*s.qx,(c[0]*s.qx,c[1]),R,CAP+8,h)[1],'o',R)
    def fit(x,p,c,y):
        """고리와 골을 서로 맞춘다. 고리에서 나온 줄이 실제로 굽는 자리로 꼭대기를 다시 셈한다"""
        q=(p,y)
        for _ in range(8): k=cw((0,0),x,q); q=sag(k,p,c(k),y,44)
        return k,q
    a1,q=fit(52,330,lambda k:(660-k[0],k[1]),176); K('M',[(0,0),a1,q,(660-a1[0],a1[1],'o',R),(660,0)])      # 바깥 다리를 세우고 골을 얕게. 가로대 없는 A 둘로 읽히지 않게
    a1,q=fit(0,470,lambda k:(470,CAP),Bo); K('N',[(0,0),a1,q,(470,CAP)])
    # ── 소문자
    yc=X-76; d=Xo-yc; W=310
    K('a',[(20,Xo),(W+20,Xo,'b',170),(W+20,Bo,'b',90),(0,Bo,'b',128),(0,262,'b',128),(W+20+e,262)])
    bowl=lambda top:[(W,240),(W,Bo,'b',190),(0,Bo,'b',150),(0,top,'b',r),(-2*r,top,'b',r),(-2*r,yc-2*r,'b',r),(d,Xo,'b',200),(W,Xo,'b',190),(W,240)]
    b=k(('C',bowl(A_-h))); G['b']=b
    K('c',[(330,Xo),(0,Xo,'b',200),(0,Bo,'b',200),(340,Bo)])
    G['d']=flipped(b,W); G['p']=b.transform(1,0,0,-1,0,XH); G['q']=turned(b,W,XH)
    K('e',[(-e,236),(W+40,236,'b',76),(W+40,Xo,'b',180),(0,Xo,'b',200),(0,Bo,'b',200),(W+30,Bo)])
    K('f',[(300,A_-h),(110,A_-h,'b',130),(110,0)],[(0,X),(270,X)])
    gy=-262+h; gz=gy+132; K('g',[(W+e,Bo),(0,Bo,'b',190),(0,Xo,'b',190),(W,Xo,'b',120),(W,gy,'b',70),(0,gy,'b',66),(0,gz,'b',66),(W+e,gz)])
    K('h',[(0,0),(0,A_-h,'b',r),(-2*r,A_-h,'b',r),(-2*r,yc-2*r,'b',r),(d,Xo,'b',200),(W-10,Xo,'b',150),(W-10,0)])
    K('n',[(0,0),(0,yc,'o',r),(d,Xo,'b',200),(W-10,Xo,'b',150),(W-10,0)]); n=G['n']
    snip=lambda x,y:rect(x-w*.58,y,x+w*.58,y+w*1.36)
    G['i']=s.union([stroke(pts((0,0),(0,XH)),w),snip(0,600)]); G['j']=s.union([k([(140,XH),(140,D_-10,'b',110),(-30,D_-10)]),snip(140,600)])
    K('k',[(0,0),(0,A_)],[(330,XH-12),waist((330,XH-12),248,(346,12),r,-h-14,h),(346,12)])
    K('l',[(0,A_),(0,Bo,'b',110),(150,Bo)])
    K('m',[(0,0),(0,yc,'o',r),(d,Xo,'b',200),(280,Xo,'b',140),(280,0)],[(280,yc-20),(280+d+20,Xo,'b',200),(560,Xo,'b',140),(560,0)],tuck=[(1,0,0)])
    K('o',ring(0,Bo,W+70,Xo))
    K('r',[(0,0),(0,yc,'o',r),(d,Xo,'b',200),(220,Xo)])
    K('s',[(310,Xo),(0,Xo,'b',120),(0,244,'b',120),(330,244,'b',120),(330,Bo,'b',120),(0,Bo)])
    K('t',[(100,640),(100,Bo,'b',130),(270,Bo)],[(0,X),(250,X)])
    G['u']=turned(n,W-10,XH)
    K('v',[(0,XH-8),sag((0,XH-8),195,(390,XH-8),Bo,44),(390,XH-8)])
    a=apex(142,438,B,366,r); K('w',[(0,XH-8),sag((0,XH-8),150,a,Bo,36),a,sag(a,430,(580,XH-8),Bo,36),(580,XH-8)])
    K('x',[(0,12),(370,XH-12)],[(0,XH-12),(370,12)])
    K('y',[(0,XH),(0,Bo,'b',170),(W+e,Bo)],[(W,XH),(W,gy,'b',150),(10,gy)])      # 꼬리를 닫지 않아 g와 갈린다
    K('z',[(10,X),(350,X,'b',66),(0,B,'b',66),(360,B)])
    # ── 숫자
    V=420; K('0',ring(0,Bo,V,To))
    K('1',[(0,530),(170,To+10,'b',44),(170,0)])
    K('2',[(20,To),(V-10,To,'b',170),(V-10,410,'b',150),(0,B,'b',70),(V,B)])
    K('3',[(20,To),(V-20,To,'b',150),(V-20,466,'b',125),waist((V-20,466),358,(V,232),60,64,h),(V,232,'b',115),(V,Bo,'b',150),(0,Bo)])
    t=sag((304,0),304,(-12,-(176-CAP)),h-6,40); K('4',[(304,0),(304,CAP-t[1],'b',40),(-12,176,'b',44),(V+16,176)])      # 위에 고리를 두면 작은 크기에서 & 나 f로 읽힌다
    K('5',[(V-30,T),(30,T,'b',60),(30,400,'b',60),(V,400,'b',190),(V,Bo,'b',190),(0,Bo)])
    six=k([(V-40,To),(0,To,'b',210),(0,Bo,'b',190),(V,Bo,'b',190),(V,420,'b',190),(-e,420)]); G['6']=six; G['9']=turned(six,V,CAP)
    K('7',[(0,T),(V,T,'b',60),(110,0)])
    K('8',('C',[(V/2,To),(26,To,'b',135),(26,500,'b',115),(V,228,'b',125),(V,Bo,'b',150),(0,Bo,'b',150),(0,228,'b',125),(V-26,500,'b',115),(V-26,To,'b',135),(V/2,To)]))
    K('&',[(500,14),(100,500,'b',110),(100,To,'b',100),(310,To,'b',100),(310,460,'b',90),(0,270,'b',120),(0,Bo,'b',140),(330,Bo,'b',170),(480,340)])
    if ext is None: return G
    # ── 부호
    bar=lambda x0,x1,y:stroke(pts((x0,y),(x1,y)),s.w); post=lambda x,y0,y1:stroke(pts((x,y0),(x,y1)),s.w); dot=lambda x,y:rect(x-w*.62,y,x+w*.62,y+w*1.44); U=lambda *p:s.union(list(p)); C_=350      # C_: 글자의 한가운데 높이
    G['.']=dot(0,0); G[':']=U(dot(0,0),dot(0,340)); G['…']=U(*[dot(x,0) for x in(0,170,340)]); G['·']=G['‧']=dot(0,C_-w*.64); K('•',ring(-62,C_-62,62,C_+62))
    tail=lambda x,y:stroke(pts((x+22,y+62),(x-34,y-104)),w); G[',']=tail(0,0); G[';']=U(tail(0,0),dot(10,340)); G["'"]=post(0,520,CAP); G['"']=U(post(0,520,CAP),post(130,520,CAP))
    q9=lambda x:k([(x,CAP),(x,612,'b',90),(x-52,516)]); G['’']=q9(0); G['”']=U(q9(0),q9(140)); G['‘']=turned(q9(0),0,CAP+516); G['“']=turned(G['”'],0,CAP+516); G['`']=stroke(pts((0,CAP),(110,560)),w)
    G['!']=U(post(0,178,CAP),dot(0,0)); G['?']=U(k([(10,To),(370,To,'b',160),(370,380,'b',140),(180,380,'b',130),(180,178)]),dot(180,0))
    G['-']=bar(0,250,300); G['–']=bar(0,440,300); G['—']=bar(0,800,300); G['_']=bar(0,500,-110); G['/']=stroke(pts((0,-90),(330,790)),w); G['\\']=stroke(pts((0,790),(330,-90)),w); G['|']=post(0,-150,850)
    par=k(('S',arcs(640,C_,640,180-45,180+45),False)); G['(']=par; G[')']=flipped(par); K('[',[(150,790),(0,790,'b',40),(0,-90,'b',40),(150,-90)]); G[']']=flipped(G['['])
    K('{',[(170,790),(60,790,'b',90)]+pin((60,C_),dn,lf,54)+[(60,-90,'b',90),(170,-90)]); G['}']=flipped(G['{'])
    K('+',[(200,C_-200),(200,C_+200)],[(0,C_),(400,C_)]); G['=']=U(bar(0,400,C_+80),bar(0,400,C_-80)); K('×',[(0,C_-150),(300,C_+150)],[(0,C_+150),(300,C_-150)]); G['÷']=U(bar(0,400,C_),dot(200,C_+100),dot(200,C_-100-w*1.28))
    G['±']=U(k([(200,C_-90),(200,C_+250)],[(0,C_+80),(400,C_+80)]),bar(0,400,C_-190)); K('<',[(370,C_+190),(0,C_,'b',44),(370,C_-190)]); G['>']=flipped(G['<']); K('~',[(0,300),(110,410,'b',110),(290,290,'b',110),(400,400)])
    K('^',[(0,470),(150,CAP+20,'b',40),(300,470)]); K('°',ring(0,CAP-150,150,CAP)); ch=lambda x,z=170:k([(x+z*.72,C_-50+z),(x,C_-50,'b',34),(x+z*.72,C_-50-z)]); G['‹']=ch(0); G['«']=U(ch(0),ch(150)); G['›']=flipped(G['‹']); G['»']=flipped(G['«'])
    G['*']=U(*[stroke(pts((40*math.cos(a),560+40*math.sin(a)),(150*math.cos(a),560+150*math.sin(a))),w) for a in(math.radians(90+60*i) for i in range(6))])
    K('#',[(120,40),(180,660)],[(0,470),(520,470)],[(340,40),(400,660)],[(0,230),(520,230)],flip=(0,))
    rg=lambda x,y,r:ring(x-r,y-r,x+r,y+r); K('%',rg(120,560,120),rg(560,140,120),[(120,0),(560,CAP)])
    K('@',[(436,500),(205,500,'b',140),(205,190,'b',140),(436,190)],[(436,520),(436,190,'b',80),(680,190,'b',130),(680,690,'b',330),(0,690,'b',330),(0,-120,'b',330),(600,-120)],tuck=[(0,0,1),(0,1,1)])
    K('$',[(225,-90),(225,Bo)],[(225,To),(225,CAP+90)],[(430,To),(0,To,'b',170),(0,350,'b',170),(450,350,'b',170),(450,Bo,'b',170),(0,Bo)],tuck=[(0,1,2),(1,0,2)])
    b1=dip(0,350,Bo,T,40); b2=dip(350,700,Bo,T,40); K('₩',[(0,CAP),dip(0,350,Bo,T,40),peak(dip(0,350,Bo,T,40)[0],dip(350,700,Bo,T,40)[0],Bo,T,40),dip(350,700,Bo,T,40),(700,CAP)],[(-60,330),(760,330)],flip=(1,3))
    K('€',[(520,To),(60,To,'b',240),(60,Bo,'b',240),(530,Bo)],[(-50,440),(400,440)],[(-50,260),(380,260)]); K('£',[(430,To),(150,To,'b',150),(150,170,'o',R),(330,B,'b',160),(470,B)],[(0,370),(350,370)])
    K('¥',[(520,CAP-12),(260,350,'b',90),(260,0)],[(0,CAP-12),(262,338)],[(60,250),(460,250)],[(60,110),(460,110)],tuck=[(1,1,0)])
    se=[(330,To),(10,To,'b',100),(10,500,'b',84),(350,404,'b',84),(350,200)]; K('§',se,[(360-x[0],CAP-x[1],*x[2:]) for x in se],tuck=[(0,1,1),(1,1,0)])
    def thin(q,f):
        a,b=s.w,s.g; s.w,s.g=a*q,b*q
        try: return f()
        finally: s.w,s.g=a,b
    O=k(ring(0,20,660,680)); G['©']=U(O,thin(.85,lambda:k([(470,490),(190,490,'b',140),(190,210,'b',140),(470,210)]))); G['℗']=U(O,thin(.85,lambda:k([(236,180),(236,510,'b',34),(446,510,'b',90),(446,330,'b',90),(236,330)]))); G['®']=U(O,thin(.85,lambda:k([(230,180),(230,510,'b',34),(440,510,'b',90),(440,346,'b',90),(230,346)],[(300,346),(450,184)],tuck=[(0,1,0),(1,0,0)])))
    G['™']=thin(.8,lambda:U(k([(0,CAP-20),(230,CAP-20)],[(115,400),(115,CAP-20)],tuck=[(1,1,0)]),k([(320,400),(320,CAP-20,'b',24),(450,500,'b',24),(580,CAP-20,'b',24),(580,400)])))
    c=C_; Z=600; q=w+s.g; mid=lambda p:p.transform(1,0,0,1,0,0)
    K('○',ring(0,c-Z/2,Z,c+Z/2)); S=[]; r0=q*.42
    for i in range(9): S+=arcs(300+(q/2 if i%2 else 0)-q/4,c,r0+i*q/2,180*i,180*i+180)
    K('●',('S',S,False)); sq=[(0,c-280),(560,c-280),(560,c+280),(0,c+280)]; cl=lambda P,r:('C',[lerp(P[-1],P[0],.5)]+[(*p,'b',r) for p in P]+[lerp(P[-1],P[0],.5)])
    K('□',cl(sq,60)); K('■',spiral(sq,16,q,60)); tr=[(0,c-280),(660,c-280),(330,c+300)]; K('△',cl(tr,44)); K('▲',spiral(tr,9,q,44)); vr=[(x,2*c-y) for x,y in tr][::-1]; K('▽',cl(vr,44)); K('▼',spiral(vr,9,q,44,1))
    di=[(330,c-350),(660,c),(330,c+350),(0,c)]; K('◇',cl(di,50)); K('◆',spiral(di,14,q,50)); st=[(330+z*math.cos(a),c-20+z*math.sin(a)) for i in range(10) for z,a in[(350 if i%2==0 else 160,math.radians(90+36*i))]]; K('☆',cl(st,26))
    pe=[(330+370*math.cos(a),c-20+370*math.sin(a)) for a in(math.radians(90+144*i) for i in range(5))]; K('★',cl(pe,40),alt=True)
    he=[(330,10,60),(670,350),(670,670,150),(385,670,110),(330,535,26),(275,670,110),(-10,670,150),(-10,350)]; K('♥',spiral(he,18,q,140))
    ar=lambda:k([(0,c),(560,c)],[(360,c+210),(590,c,'b',40),(360,c-210)],tuck=[(0,1,1)]); A0=ar(); G['→']=A0; G['←']=flipped(A0); G['↑']=A0.transform(0,1,-1,0,0,60); G['↓']=A0.transform(0,-1,1,0,0,640)
    G['※']=U(k([(40,c-230),(500,c+230)],[(40,c+230),(500,c-230)]),dot(270,c+170),dot(270,c-170-w*1.28),dot(70,c-w*.64),dot(470,c-w*.64))
    # 낫표와 꺾쇠표는 한글 높이에 맞춘다
    y0,y1=s.Y0+h,s.Y0+s.H-h; hf=(y1-y0)*.5
    K('「',[(240,y1),(0,y1,'b',30),(0,y1-hf)]); G['」']=turned(G['「'],0,y0+y1); dn_=[(260,y1+0),(0,y1),(0,y1-hf-60),(110,y1-hf-60),(110,y1-110),(260,y1-110)]; K('『',cl(dn_[::-1],26)); G['』']=turned(G['『'],0,y0+y1)
    an=lambda x:k([(x+210,y1),(x,(y0+y1)/2,'b',40),(x+210,y0)]); G['〈']=an(0); G['〉']=flipped(an(0)); G['《']=U(an(0),an(130)); G['》']=flipped(G['《']); K('〔',[(170,y1),(0,y1-150,'b',60),(0,y0+150,'b',60),(170,y0)]); G['〕']=flipped(G['〔'])
    lb=[(0,y0),(230,y0),(110,(y0+y1)/2),(230,y1),(0,y1)]; K('【',('C',[(0,(y0+y1)/2-60),(0,y0,'b',30),(230,y0,'b',26),(105,y0+230,'b',160),(105,y1-230,'b',160),(230,y1,'b',26),(0,y1,'b',30),(0,(y0+y1)/2-60)])); G['】']=flipped(G['【'])
    K('。',ring(0,14,130,144)); G['、']=stroke(pts((0,150),(120,0)),w)
    if not ext: return G
    # ── 두 글자를 겹치거나 획을 덧대면 고리가 엉키는 것들. 모두 새로 엮는다
    lo=D_-10; yq=A_-h; mv=lambda P,dx,dy=0:[(q[0]+dx,q[1]+dy,*q[2:]) for q in P]
    def plus(c,*L,hide=()):
        """글자 c에 줄을 더 얹는다. hide: (더한 줄의 차례, 숨는 끝, 위 줄)"""
        a,q=Q[c]; n=len(a); return k(*a,*L,flip=q.get('flip',()),tuck=[*q.get('tuck',()),*((n+i,e,j) for i,e,j in hide)])
    G['Æ']=k([(0,0),(330,T,'b',60),(800,T)],[(440,T),(440,B,'b',150),(810,B)],[(330*300/T,300),(730,300)],tuck=[(1,0,0),(2,0,0)])
    G['Œ']=k([(820,To),(0,To,'b',240),(0,Bo,'b',240),(830,Bo)],[(440,To),(440,Bo)],[(440,350),(750,350)],tuck=[(1,0,0),(1,1,0),(2,0,1)])
    a1=W+20; a2=a1+98; a3=a2+340; G['æ']=k([(20,Xo),(a1,Xo,'b',150),(a1,Bo,'b',90),(0,Bo,'b',128),(0,250,'b',128),(a3,250,'b',70),(a3,Xo,'b',170),(a2,Xo,'b',170),(a2,Bo,'b',170),(a3-10,Bo)])
    a1=W+50; a2=a1+110; a3=a2+340; G['œ']=k([(a3-10,Bo),(a2,Bo,'b',180),(a2,Xo,'b',170),(a3,Xo,'b',170),(a3,236,'b',70),(a1,236,'b',80),(a1,Xo,'b',170),(0,Xo,'b',190),(0,Bo,'b',190),(a1,Bo,'b',170),(a1,200)],tuck=[(0,1,0)])
    G['Þ']=k([(0,0),(0,CAP)],[(0,575),(440,575,'b',170),(440,165,'b',170),(-e,165)],tuck=[(1,0,0)])
    G['þ']=k(('C',[(W,240),(W,Bo,'b',190),(d,Bo,'b',200),(-2*r,XH-yc+2*r,'b',r),(-2*r,XH-yq,'b',r),(0,XH-yq,'b',r),(0,yq,'b',r),(-2*r,yq,'b',r),(-2*r,yc-2*r,'b',r),(d,Xo,'b',200),(W,Xo,'b',190),(W,240)]),flip=(0,))
    G['ð']=k([(14,A_-2),(W+30,540,'b',250),(W+30,Bo,'b',190),(0,Bo,'b',190),(0,430,'b',170),(W+30+e,430)],[(72,545),(300,735)])
    G['Đ']=G['Ð']=plus('D',[(-100,350),(170,350)]); br=[(-2*r-80,604),(80,604)]; G['đ']=flipped(k(('C',bowl(yq)),br),W); G['ħ']=plus('h',br); G['Ħ']=k([(0,0),(0,CAP)],[(500,0),(500,CAP)],[(0,320),(500+e,320)],[(-84,540),(584,540)],tuck=[(2,0,0)])
    G['Ŋ']=k([(0,0),(0,crown((0,0),0,(480,184),R,CAP+8,h)[1],'o',R),(480,150)],[(480,CAP),(480,-130,'b',110),(290,-130)],tuck=[(0,1,1)]); G['ŋ']=k([(0,0),(0,yc,'o',r),(d,Xo,'b',200),(W-10,Xo,'b',150),(W-10,lo,'b',110),(W-190,lo)])
    G['ß']=k([(0,0),(0,yq,'b',165),(320,yq,'b',130),(320,440,'b',100),(160,440,'b',56),(160,318,'b',56),(370,318,'b',150),(370,Bo,'b',150),(120,Bo)])
    G['ẞ']=k([(0,0),(0,To,'b',220),(430,To,'b',60),(230,430,'b',40),(480,430,'b',205),(480,Bo,'b',205),(180,Bo)])
    G['Ł']=plus('L',[(-110,300),(150,440)]); G['ł']=plus('l',[(-110,330),(125,456)]); G['Ŧ']=plus('T',[(110,340),(410,340)]); G['ŧ']=plus('t',[(0,236),(230,236)])
    G['Ø']=plus('O',[(20,-60),(520,760)]); G['ø']=plus('o',[(16,-60),(W+54,540)]); G['ĸ']=k([(0,0),(0,XH)],[(330,XH-12),waist((330,XH-12),248,(346,12),r,-h-14,h),(346,12)])
    # 갈고리 꼬리: 밑줄이 있으면 그 뒤에서 나오고, 다리로 끝나는 글자는 다리와 틈을 둔다
    og=lambda x,y=Bo,q=1:[(x,y),(x-54*q,-152,'b',46),(x+84*q,-152)]; ced=lambda x:og(x,Bo,-1); leg=lambda x,q=1:og(x,-s.g-8,q); com=lambda x:[(x+18,-60),(x-26,-190)]
    for a0,b0,x in zip('ÇçŞşţ','CcSst',(250,175,200,150,175)): G[a0]=plus(b0,ced(x),hide=[(0,0,0)])
    for a0,b0,x in zip('ȘșȚțĶķĻļŅņŖŗĢ','SsTtKkLlNnRrG',(225,165,260,160,245,170,220,60,240,170,225,30,270)): G[a0]=plus(b0,com(x))
    G['Ţ']=plus('T',leg(250,-1)); G['Ą']=plus('A',leg(548)); G['Į']=plus('I',leg(0)); G['į']=s.union([G['i'],k(leg(0))])
    G['ą']=plus('a',og(235),hide=[(0,0,0)]); G['ę']=plus('e',og(225),hide=[(0,0,0)]); G['Ų']=plus('U',og(270),hide=[(0,0,0)]); G['Ę']=plus('E',og(330),hide=[(0,0,(1,))])
    G['ų']=turned(plus('n',[(W-10-x,XH-y,*q) for x,y,*q in og(140)],hide=[(0,0,0)]),W-10,XH)
    G['¢']=plus('c',[(190,-104),(190,Bo)],[(190,Xo),(190,XH+104)],hide=[(0,1,0),(1,0,0)]); G['µ']=G['μ']=G['h'].transform(1,0,0,-1,0,XH)
    # ── 그리스
    gate=lambda W_,y0,y1,r_:[(0,y0),(0,y1,'b',r_),(W_,y1,'b',r_),(W_,y0)]; sig=lambda y0,y1,W_:[(W_-10,y1),(0,y1,'b',44),(W_*.46,(y0+y1)/2,'o',R),(0,y0,'b',44),(W_+10,y0)]
    G['Π']=k(gate(480,0,T,80)); G['∏']=k(gate(560,-100,790,90)); G['Σ']=k(sig(B,T,450)); G['∑']=k(sig(-100,790,540)); G['Θ']=plus('O',[(0,350),(540,350)],hide=[(0,0,0),(0,1,0)])
    G['Φ']=k(ring(0,110,560,590),[(280,0),(280,CAP)]); G['Ψ']=k([(0,CAP),(0,180,'b',240),(540,180,'b',240),(540,CAP)],[(270,0),(270,CAP)])
    G['Ω']=k([(-10,B),(190,B,'b',56),(0,270,'b',150),(0,To,'b',260),(540,To,'b',260),(540,270,'b',150),(350,B,'b',56),(550,B)])
    G['α']=k([(430,XH-10),(250,Bo,'b',140),(0,Bo,'b',190),(0,Xo,'b',190),(250,Xo,'b',140),(430,10)])
    G['β']=k([(0,lo),(0,yq,'b',150),(320,yq,'b',130),(320,440,'b',105),waist((320,440),350,(370,215),54,l0-8,h),(370,215,'b',110),(370,Bo,'b',140),(-e,Bo)])
    G['γ']=k([(0,XH-8),nadir(0,400,lo,XH,r),(400,XH-8)]); G['δ']=k([(320,yq),(60,yq,'b',95),(60,570,'b',95),(W+60,400,'b',150),(W+60,Bo,'b',190),(0,Bo,'b',190),(0,Xo-20,'b',190),(230,Xo-20)],tuck=[(0,1,0)])
    G['ε']=flipped(k([(10,Xo),(300,Xo,'b',100),(300,332,'b',84),waist((300,332),262,(316,176),46,84,h),(316,176,'b',80),(316,Bo,'b',100),(0,Bo)]))
    end=lambda x:[(x,Bo,'b',84),(x,-150,'b',74),(x-120,-150)]; G['ζ']=k([(20,yq),(340,yq,'b',40),(0,270,'b',190),(0,Bo,'b',150)]+end(290)); G['ς']=k([(330,Xo),(0,Xo,'b',200),(0,Bo,'b',170)]+end(290))
    G['ξ']=flipped(k([(0,yq),(250,yq,'b',100),(250,500,'b',100),waist((250,500),412,(300,260),52,40,h),(300,260,'b',120),(300,Bo,'b',150)]+[(300-x,y,*q) for x,y,*q in end(290)]),300)
    G['η']=k([(0,0),(0,yc,'o',r),(d,Xo,'b',200),(W-10,Xo,'b',150),(W-10,lo-h)]); G['θ']=k(ring(0,Bo,380,To),[(0,350),(380,350)],tuck=[(1,0,0),(1,1,0)])
    G['λ']=k([(20,A_-20),(400,12)],[(0,12),(184,420)],tuck=[(1,1,0)]); G['π']=k([(-20,X),(430,X)],[(80,0),(80,X)],[(330,0),(330,X)],tuck=[(1,1,0),(2,1,0)])
    G['σ']=k([(470,Xo),(0,Xo,'b',200),(0,Bo,'b',200),(380,Bo,'b',200),(380,Xo)],tuck=[(0,1,0)]); G['τ']=k([(0,X),(350,X)],[(170,X),(170,Bo,'b',120),(310,Bo)],tuck=[(1,0,0)]); G['υ']=k([(0,XH),(0,Bo,'b',180),(360,Bo,'b',180),(360,XH)])
    G['φ']=k(ring(0,Bo,400,Xo),[(200,lo),(200,A_)]); G['χ']=k([(0,lo),(390,XH-12)],[(0,XH-12),(390,lo)]); G['ψ']=k([(0,XH),(0,Bo,'b',190),(420,Bo,'b',190),(420,XH)],[(210,lo),(210,A_)])
    # ── 셈과 화살표와 도형. 모두 같은 굵기로
    G['√']=k([(0,330),sag((0,330),150,(350,T+80),Bo,40),(350,T+80,'b',40),(670,T+80)]); itg=[(310,810),(155,810,'b',120),(155,-110,'b',120),(0,-110)]; G['∫']=k(itg); G['∬']=k(itg,mv(itg,210)); G['∮']=k(ring(35,c-120,275,c+120),itg)
    G['∞']=k(('C',[(0,c),(0,c+130,'b',125),(210,c+130,'b',95),(390,c-130,'b',95),(600,c-130,'b',125),(600,c+130,'b',125),(390,c+130,'b',95),(210,c-130,'b',95),(0,c-130,'b',125),(0,c)]))
    G['∝']=k([(520,c+130),(390,c+130,'b',95),(210,c-130,'b',95),(0,c-130,'b',125),(0,c+130,'b',125),(210,c+130,'b',95),(390,c-130,'b',95),(520,c-130)])
    G['⊥']=k([(0,c-180),(400,c-180)],[(200,c+190),(200,c-180)],tuck=[(1,1,0)]); G['∨']=k([(0,c+190),sag((0,c+190),190,(380,c+190),c-190,40),(380,c+190)]); G['∧']=k([(0,c-190),apex(0,380,c-190,c+190,52),(380,c-190)])
    cup=[(0,c+190),(0,c-180,'b',185),(380,c-180,'b',185),(380,c+190)]; G['∪']=k(cup); G['∩']=k([(x,2*c-y,*q) for x,y,*q in cup]); cu=[(390,c+180),(0,c+180,'b',178),(0,c-180,'b',178),(390,c-180)]
    G['⊂']=k(cu); G['⊆']=s.union([k(mv(cu,0,60)),bar(0,390,c-210)]); G['∈']=k(cu,[(0,c),(350,c)],tuck=[(1,0,0)]); G['∠']=k([(330,c+210),(0,c-190,'b',36),(410,c-190)])
    for a0,b0 in('⊃⊂','⊇⊆','∋∈'): G[a0]=flipped(G[b0])
    G['≠']=k([(0,c+80),(400,c+80)],[(0,c-80),(400,c-80)],[(90,c-220),(310,c+220)]); G['¬']=k([(0,c+40),(400,c+40,'b',30),(400,c-120)]); G['⌒']=k(('S',arcs(200,c-170,290,42,138),False))
    hd=[(400,c+200),(620,c,'b',40),(400,c-200)]; tl=[(700-x,y,*q) for x,y,*q in hd]; hd=mv(hd,110); tl=mv(tl,-110+0); G['↔']=k([(-20,c),(720,c)],hd,tl,tuck=[(0,1,1),(0,0,2)]); G['↕']=G['↔'].transform(0,1,-1,0,0,0)
    hd=[(370,c+220),(600,c,'b',40),(370,c-220)]; G['⇒']=k([(0,c+46),(552,c+46)],[(0,c-46),(552,c-46)],hd,tuck=[(0,1,2),(1,1,2)]); hd=mv(hd,140); tl=[(740-x,y,*q) for x,y,*q in hd]; G['⇔']=k([(48,c+46),(692,c+46)],[(48,c-46),(692,c-46)],hd,tl,tuck=[(0,1,2),(1,1,2),(0,0,3),(1,0,3)])
    G['◎']=k(ring(0,c-Z/2,Z,c+Z/2),ring(145,c-155,455,c+155)); G['⊙']=s.union([G['○'],ell(300,c,62,62)]); 
    o=[]; ro=Z/2-q; i=0      # 반달은 겹겹의 반원을 한 줄로 오가며 채운다
    while ro>q*.5: y=c+(-1 if i%2<1 else 1)*(ro-q/2); o+=arcs(330,c,ro,*((90,270) if i%2<1 else (270,90)))+(arcs(330,y,q/2,*((-90,90) if i%2<1 else (90,-90))) if ro-q>q*.5 else []); ro-=q; i+=1
    G['◐']=s.union([k(ring(330-Z/2,c-Z/2,330+Z/2,c+Z/2)),stroke(o,w)]); G['◑']=flipped(G['◐'])
    G['♀']=k(ring(170,c-30,490,c+290),[(330,c-370),(330,c-30)],[(200,c-200),(460,c-200)],tuck=[(1,1,0)]); G['♂']=k(ring(40,c-310,400,c+50),[(347,c-3),(612,c+262)],[(400,c+280),(630,c+280,'b',30),(630,c+50)],tuck=[(1,0,0),(1,1,2)])
    for a0,ys in('†',(480,)),('‡',(500,170)): G[a0]=k([(180,-90),(180,CAP)],*([(0,y),(360,y)] for y in ys))
    G['ſ']=k([(0,0),(0,A_-h,'b',150),(190,A_-h)]); G['¸']=stroke(way([(0,-26),(27,-152),(-84,-152)],46),w); G['˛']=stroke(way([(0,-26),(-27,-152),(84,-152)],46),w)
    # 트럼프와 음표. 꼭지와 기둥은 줄 하나이고 똬리 뒤에 선다
    sp=[(330+(x-330)*.95,722-y*.8,*q_) for x,y,*q_ in he][::-1]; ft=[(200,h),(460,h)]; po=lambda y_:post(330,w+s.g,y_); hw=lambda P:('C',[lerp(P[-1],P[0],.5)]+[(x,y,'b',(q_ or [120])[0]) for x,y,*q_ in P]+[lerp(P[-1],P[0],.5)]); G['♡']=k(hw(he)); G['♠']=U(k(spiral(sp,21,q,120,7)),k(ft),po(146)); G['♤']=U(k(hw(sp)),k(ft),po(146))
    def coil(x,y,n,a):
        o=[]
        for i in range(n): b=math.radians(a); t=(q/4 if i%2 else -q/4); o+=arcs(x+t*math.cos(b),y+t*math.sin(b),q*.42+i*q/2,a+180*i,a+180*i+180)
        return stroke(o,w)
    G['♣']=U(coil(330,556,4,90),coil(142,266,4,210),coil(518,266,4,330),k(ft),po(330)); G['♧']=U(k(ring(196,430,464,698)),k(ring(8,134,276,402)),k(ring(384,134,652,402)),k(ft),po(330))
    hd=lambda x:[(x,h+154),(x-172,h+154,'b',74),(x-172,h,'b',74),(x,h,'b',74)]      # 음표 머리는 기둥에서 이어진 고리다. 끝은 기둥 뒤로 들어간다
    no=hd(200)+[(200,CAP-h,'b',44),(560,CAP-h,'b',44)]+hd(560)[::-1]; G['♩']=k(hd(240)+[(240,CAP)],tuck=[(0,0,0)]); G['♪']=k(hd(240)+[(240,CAP-40,'b',30),(400,520,'b',90),(400,370)],tuck=[(0,0,0)])
    G['♫']=k(no,tuck=[(0,0,0),(0,1,0)]); G['♬']=k(no,[(200,560),(560,560)],tuck=[(0,0,0),(0,1,0),(1,0,0),(1,1,0)])
    ck=[(0,c-20),(180,c-240,'b',36),(560,c+290)]; G['✓']=k(ck); G['✔']=thin(1.7,lambda:k(ck)); G['✕']=k([(0,c+270),(480,c-270)],[(0,c-270),(480,c+270)]); G['☑']=k(cl(sq,60),[(130,c+10),(280,c-150,'b',36),(650,c+330)]); G['☐']=G['□']; bx=[(0,c-260),(760,c-260),(760,c+260),(0,c+260)]; G['✉']=k(cl(bx,40),[(10,c+250),(380,c-40,'b',60),(750,c+250)],tuck=[(1,0,0),(1,1,0)])
    return G
@functools.lru_cache(None)
def fat(q): return forms(Wire(tv=48*q,th=48*q,g=16*q**.7),True)
@functools.lru_cache(None)
def slim(q,x): return forms(Wire(tv=48*q,th=48*q,g=16*q**.7,qx=x),None)
def fit(q): return fat(min((1.2,1.35,1.5,1.7),key=lambda a:abs(a-q)))
def pile(*ps):
    r=Path()
    for p in ps: p.draw(r.getPen())
    return r
def sc(p,k,x=0,y=0): return p.transform(k,0,0,k,x,y)
def small():
    """줄여 쓰는 글자. 굵게 그려 줄여서 줄의 굵기와 엇갈림 틈을 지킨다"""
    G={}; B=fat(1.35); k=.58; line=lambda a,b,y:stroke(pts((a,y),(b,y)),36); wd=lambda p:p.bounds[2]-p.bounds[0]
    for i in range(10): G['⁰¹²³⁴⁵⁶⁷⁸⁹'[i]]=sc(B[str(i)],k,0,CAP*(1-k)); G['₀₁₂₃₄₅₆₇₈₉'[i]]=sc(B[str(i)],k,0,-CAP*.16)
    G['ⁿ']=sc(B['n'],k,0,CAP-XH*k)
    for a,c in('ªa','ºo'): p=sc(B[c],k,0,CAP-XH*k); b=p.bounds; G[a]=pile(p,line(b[0],b[2],b[1]-60))
    G['⁄']=stroke(pts((0,-10),(230,CAP+10)),40); k=.54
    for a,x,y in('½12','¼14','¾34','⅓13','⅔23','⅛18','⅜38','⅝58','⅞78'):
        p,q=sc(B[x],k,0,CAP*(1-k)),sc(B[y],k); X=p.bounds[2]-52; G[a]=pile(p,stroke(pts((X,-10),(X+230,CAP+10)),40),q.transform(1,0,0,1,X+178-q.bounds[0],0))
    return G
def old(s):
    """옛 낱자. 줄 굵기를 지키며 새로 그린다. 아래아는 홀자의 짧은 획과 같은 고리 하나다"""
    G={}; A=s.ADV; cx,cy=s.X0+s.W/2,s.Y0+s.H/2; a,b,c,d=cx-405,cy-335,cx+405,cy+335; w=s.th
    def j_(j,x0,y0,x1,y1,f=1): s.set(w*f,s.rad(w*f,'R',min(c-a,(x1-x0)*1.5))); s.o=None; return s.union(s.jamo(j,(x0,y0,x1,y1),s.w,s.w,'A'))
    def yes(x0,y0,x1,y1): s.set(w,60); q=y1-120; return s.union(s.jo((x0,y0,x1,q),w,w,'A')+[s.post((x0+x1)/2,q+s.g,y1)])
    def hh(x0,y0,x1,y1): s.set(w,60); return s.union([p for i,p in enumerate(s.jh((x0,y0,x1,y1+2*s.R),w,w,'A')) if i!=1])
    def tri(x0,y0,x1,y1):
        """ㅅ과 같은 매듭. 엇갈림도 ㅅ처럼 오른 다리가 위로 지난다. 두 귀를 휘어 깎인 만큼 밑변을 넓힌다"""
        s.set(w,min(84,(x1-x0)*.16)); W=x1-x0; x0,y0,x1,y1=s.I((x0,y0,x1,y1)); m=(x0+x1)/2; r=max(38,min(70,W*.11)); e=0
        for _ in range(4): p=knit(s,('C',[(m,y0),(x0-e,y0,'b',r),(*s.apex(x0-e,x1+e,y0,y1,s.R),'o',s.R),(x1+e,y0,'b',r),(m,y0)])); q=p.bounds; e+=(W-q[2]+q[0])/2
        return p
    fn={'ㆁ':yes,'ㆆ':hh,'ㅿ':tri}; dr=lambda j,*q:fn[j](*q) if j in fn else j_(j,*q); dot=lambda x,y,r=84:stroke(oval(x,y,r,r),w,closed=True,ang=91)
    for j,x,y,z in(('ㆁ',352,-20,740),('ㆆ',352,20,686),('ㅿ',330,24,690)): G[j]=dr(j,cx-x,y,cx+x,z)      # ㅇ ㅎ ㅅ과 같은 너비
    def row(t,wd,g=44):
        k=(c-a-g*(len(t)-1))/sum(wd); x=a; o=[]
        for j,v in zip(t,wd): o.append(dr(j,x,b,x+v*k,d)); x+=v*k+g
        return pile(*o)
    for j,t,v in(('ㆂ','ㆁㅅ',(1,1.05)),('ㆃ','ㆁㅿ',(1,1.05)),('ㅨ','ㄴㅿ',(1,1.1)),('ㅬ','ㄹㅿ',(1,1.05)),('ㅭ','ㄹㆆ',(1,1.05)),('ㅰ','ㅁㅿ',(1.1,1.05)),('ㅩ','ㄹㄱㅅ',(1,.85,1.1)),('ㅫ','ㄹㅂㅅ',(.95,1.2,1.05)),('ㅴ','ㅂㅅㄱ',(1.2,1.08,.85)),('ㅵ','ㅂㅅㄷ',(1.2,1.05,.95))): G[j]=row(t,v,44 if len(t)<3 else 36)
    for j,t in zip('ㅱㅸㅹㆄ','ㅁㅂㅃㅍ'): G[j]=pile(j_(t,cx-335,cy-20,cx+335,d+40),j_('ㅇ',cx-300,b-40,cx+300,cy-64))
    G['ㆍ']=dot(cx,cy); G['ㆎ']=pile(dot(cx-190,cy),s.alone('ㅣ').transform(1,0,0,1,170,0))
    for j,h_,v_ in(('ㆇ','ㅛ','ㅑ'),('ㆈ','ㅛ','ㅒ'),('ㆉ','ㅛ','ㅣ'),('ㆊ','ㅠ','ㅕ'),('ㆋ','ㅠ','ㅖ'),('ㆌ','ㅠ','ㅣ')):
        v=s.alone(v_); q=v.bounds; v=v.transform(1,0,0,1,s.X0+s.W-q[2]-20,0); q=v.bounds; o=s.plan('ㅇ',h_,'',1); s.set(o['th'],o['R']); s.o=o; o['hx0']=s.X0+10; o['hx1']=q[0]-44; p=s.union(s.beam(o,(o['cx0'],o['c0'],o['cx1'],o['c1']))); z=p.bounds; G[j]=pile(p.transform(1,0,0,1,0,cy-70-(z[1]+z[3])/2),v)
    return G
def units(A,cx,k=.72):
    """단위 글자. 소문자 키(353)와 줄 굵기는 어디서나 같고, 넓은 것은 뼈대의 가로만 줄인다. 그래도 넘치는 몇만 통째로 작다"""
    def word(t,k,x):
        q=(44 if k>.7 else 40 if k>.6 else 34)/48/k; B=slim(q,x); w=48*q; gap=(58 if x>.9 else 48)*(.72/k)**.5; o=[]; l=0
        for c in t:
            if c in '²³': p=sc(fat(1.7)['23'['²³'.index(c)]],.6,0,CAP*.42)
            elif c in 'µμ': p=B['h'].transform(1,0,0,-1,0,XH)
            elif c=='/': p=stroke(pts((0,-70),(270*x,CAP+50)),w)
            elif c=='.': p=rect(-w*.62,0,w*.62,w*1.3)
            else: p=B.get(c) or fat(1.35)[c]
            b=p.bounds; o.append(p.transform(1,0,0,1,l-b[0],0)); l+=b[2]-b[0]+gap*(.7 if c in '/.' else 1)
        return sc(pile(*o),k)
    G={}; lim=A*.95; wd=lambda p:p.bounds[2]-p.bounds[0]
    for a,t in UNIT.items():
        if set(t)-set(fat(1.35))-set('²³µ'): continue
        for z in(k,k*.86,k*.74):
            n,m=wd(word(t,z,1)),wd(word(t,z,.64)); x=1 if n<=lim else .64+.36*(lim-m)/(n-m)
            if x>=.57: break
        x=max(.5,1 if x>=1 else math.floor(x*14)/14); p=word(t,z,x); b=p.bounds; r=min(1,A*.97/(b[2]-b[0])); p=sc(p,r) if r<1 else p; b=p.bounds; G[a]=p.transform(1,0,0,1,cx-(b[0]+b[2])/2,0)
    return G
def extra(H):
    """한글 칸에 그대로 앉히는 것: 동그라미와 괄호 속 글자, 단위, 옛 낱자"""
    s=H.__class__(); A=s.ADV; cx,cy=A/2,350; G={}; W0=44; disc=lambda r=420,w=W0:stroke(oval(cx,cy,r,r),w,closed=True,ang=91); pr=stroke(arcs(960,cy,920,180-26,180+26),W0); pl=pr.transform(1,0,0,1,30-pr.bounds[0],0); pr=pl.transform(-1,0,0,1,A,0)
    def word(t,k,gap=58,w=W0):
        """글자를 이어 k배로. 줄 굵기는 W0에 맞춘다"""
        B=fit(w/48/k); x=0; o=[]
        for c in t:
            if c=='²' or c=='³': p=sc(fat(1.7)['23'['²³'.index(c)]],.6,0,CAP*.42)
            elif c=='µ': p=fat(1.35)['h'].transform(1,0,0,-1,0,XH)
            else: p=B[c]
            b=p.bounds; o.append(p.transform(1,0,0,1,x-b[0],0)); x+=b[2]-b[0]+gap
        return sc(pile(*o),k)
    def mid(p,x=cx,y=cy): b=p.bounds; return p.transform(1,0,0,1,x-(b[0]+b[2])/2,y-(b[1]+b[3])/2)
    def inn(t,w,h,k,q=W0): p=word(t,k,w=q); b=p.bounds; z=min(1,w/(b[2]-b[0]),h/(b[3]-b[1])); return mid(word(t,k*z,w=q) if z<1 else p)
    ball=ell(cx,cy,442,442); O=disc()
    def same(ts,w,h,k,q=W0): B=[word(t,k,w=q).bounds for t in ts]; return k*min([1]+[min(w/(b[2]-b[0]),h/(b[3]-b[1])) for b in B])
    one=[str(i) for i in range(10)]; two=[str(i) for i in range(10,21)]; z=[[same(t,w,h,k,q) for t,k in((one,.66),(two,f))] for w,h,f,q in((560,470,.56,W0),(520,480,.54,W0),(560,470,.56,54))]      # 한 자리는 한 자리끼리, 두 자리는 두 자리끼리 같은 크기
    for i in range(21):
        t=str(i); d=i>9; p=pile(O,mid(word(t,z[0][d]))); G[chr(0x245F+i) if i else '⓪']=p
        if i: G[chr(0x2473+i)]=pile(pl,mid(word(t,z[1][d])),pr)
        if i<11: G[chr(0x2775+i) if i else '⓿']=minus(ball,mid(word(t,z[2][d],w=54)))      # 까만 바탕에서는 흰 줄이 가늘어 보인다
    for i in range(26):
        c=chr(65+i); G[chr(0x24B6+i)]=pile(O,inn(c,540,440,.62)); p=inn(c.lower(),520,560,.68); G[chr(0x24D0+i)]=pile(O,p); G[chr(0x249C+i)]=pile(pl,p,pr)
    F=Wire(tv=74,th=74,g=22)
    for i,(j,g) in enumerate(zip('ㄱㄴㄷㄹㅁㅂㅅㅇㅈㅊㅋㅌㅍㅎ','가나다라마바사아자차카타파하')):
        p,q=mid(sc(F.alone(j),.62)),mid(sc(F.syl(*dc(g)),.6)); G[chr(0x3260+i)]=pile(O,p); G[chr(0x326E+i)]=pile(O,q); G[chr(0x3200+i)]=pile(pl,p,pr); G[chr(0x320E+i)]=pile(pl,q,pr)
    G['㈜']=pile(pl,mid(sc(F.syl(*dc('주')),.6)),pr); G['㉾']=pile(O,mid(sc(F.syl(*dc('우')),.6)))
    def mark(r=58,k=.6,e=244,g=22):
        """㉿ 표준 꼴: 동그라미를 도는 줄 하나가 양옆에서 안으로 굽어 S가 되고 그 사이에 K가 선다. 두 끝은 맞은편 굽이 밑으로 들어간다"""
        m=420-r; a=math.degrees(math.asin(r/m)); x=cx-math.sqrt(m*m-r*r); S=arcs(cx,cy,420,8,180-a)+arcs(x,cy+r,r,180-a,270); n=length(S); T=Str(S+pts((x,cy),(2*cx-x,cy))+[tuple((2*cx-p[0],2*cy-p[1]) for p in c[::-1]) for c in S[::-1]]); q=n+cx-e-x; h=W0/2+g
        return pile(rib(T,W0,edges(T,0,1,W0,near(T,T.T-n+20),h),(q,q)),rib(T,W0,(T.T-q,)*2,edges(T,T.T,-1,W0,near(T,n-20),h)),mid(word('K',k)))
    G['㉿']=mark()
    G.update(units(A,cx)); G.update(old(H.__class__())); return G
def latin(H):
    G={**small(),**forms(H.__class__(),True)}
    for c in 'bhpþħµμ': G[c]=(G[c],14,0)      # 귀고리 쪽 여백을 조금 더 둔다
    for c in 'dqđ': G[c]=(G[c],0,14)
    return G
if __name__=='__main__':
    H=Wire(); proof(H,[(330,'가나다라마'),(330,'바사아자차'),(330,'카타파하의')],TMP+'/f3.png')
