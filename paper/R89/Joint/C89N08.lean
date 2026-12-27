import Close88
import A88N05

/-!
R89 C08 | Chen weight on logarithmic prime bands | lab1, Shanghai 2026-12-27
Independent continuous main-term model, not an unconditional estimate for D12.
For even N >= threshold use z=.043 and D=.499899 (exponents), x=log q/log N.
Keep rough complements with 0.999999 < log(N-p)/log N < 1.
Bands a through m have endpoints
43 58 78 100 125 150 180 210 240 270 300 320 334 1000 in thousandths.
For each sorted subword v of k marked factors (including multiplicities),
add (-1)^k C[v]/10^9. Count positions, not just distinct labels. Include
the empty word. All coefficients outside the supplied dictionary are zero.
The integer check below covers every sorted word whose sum of lower
endpoints is <=1000 and sum of upper endpoints is >=1000. This includes
all actual words in the retained window. Charge only the positive part
on triples. Repeated *prime* factors require a separate error in passing
from squarefree progression sums to these multiplicity conventions.

Normalized linear sieve model. Set f=0 up to 2, F=1 up to 3, then
f'(s)=F(s-1)/(s-1), F'(s)=f(s-1)/(s-1), respectively. These are scaled
functions (s times the ordinary linear sieve functions divided by 2 exp(gamma)).
For a word v integrate 4 f((D-u)/z)/(D-u) for even k, 4 F((D-u)/z)/(D-u)
for odd k against product dx_i/x_i on its band rectangle, u=sum x_i.
Take the even kernel zero for u >= D-2z. Divide each integral by the
product of factorials of the band multiplicities and multiply by the
signed coefficient. For s<1 in the upper terms, the model uses a
smaller sieving limit. For each positive triple integrate 8.002/(x y t)
with t=1-x-y against dx dy on its three bands, with the same factorial
convention. No double charging of the sorted triples.

Integer verification in units of 10^-12 H, independently of LP optimality
 k=0   +26114365888567
 k=1   -34840863605094
 k=2   +17790559296543
 k=3    -5302182403993
 k=4     +612279199687
 k=5      -68731779656
 linear  +4305426596054
 switch  -3291293331492
 net     +1014133264562
317 nonzero coefficients, 51886 words, 42 positive triple types.
The model leaves 0.014133264562 H for all losses to get strictly past H.
This does not on its own pay the full b170 sector. In particular, the
switching coefficient is 8.002, not the conjectural 2.

The embedded Python 3 checker uses only integers and the standard library.
Run in this directory with the following shell command
sed -n '/^BEGIN_C08$/,/^END_C08$/p' C89N08.lean | sed '1d;$d' | python3 -B
The numerical integral enclosures and exhaustive word check are separate
from Lean's verification of the arithmetic and the counting reductions.
BEGIN_C08
from math import comb, factorial, prod
from collections import Counter
from array import array
E=[43,58,78,100,125,150,180,210,240,270,300,320,334,1000]
U=10**9
def ceil(a,b):return -(-a//b)
def sets(p,r=0):
 if r==len(p):yield "",1;return
 c,n=p[r]
 for w,q in sets(p,r+1):
  for k in range(min(n,5-len(w))+1):
   yield c*k+w,q*comb(n,k)
def run(C):
 count=[0]*24; T={}
 def visit(p='',lo=0,hi=0,m=0):
  if hi>=1000:
   n=len(p);count[n]+=1
   W=sum((-1)**len(v)*q*C.get(v,0) for v,q in sets(list(Counter(p).items())))
   if n<=2:assert W<=U
   if n>=4:assert W<=0,(p,W)
   if n==3 and W>0:
    assert W<=U and p[1]>='g',(p,W)
    T[p]=W
  for j in range(m,13):
   if lo+E[j]>1000:break
   visit(p+chr(97+j),lo+E[j],hi+E[j+1],j)
 visit()
 print("shapes",count,sum(count),"triples",len(T))
 return T
def weights(s):
 C={}
 for t in s.split():
  v,x=t.split(':')
  C[v]=int(x)+(int(bool(len(v)%2)) if v else 0)
 return C
def sieve(C,n=400000,M=40000):
 Q=10**14
 f=array('Q',[0])*(n+1); F=array('Q',[Q])*(n+1)
 g=f[:]; G=F[:]
 for i in range(1,11*n+1):
  f.append(f[-1]+(F[i-1]//i if i>n else 0))
  F.append(F[-1]+f[i-1]//i)
  g.append(g[-1]+(ceil(G[i],i-1) if i>n else 0))
  G.append(G[-1]+(ceil(g[i],i-1) if i>n else 0))
 def price(p):
  up=len(p)%2
  D=2*M*499899//1
  W=2*M*43000
  base=1;off=0;mass=1
  for v in p:
   i=ord(v)-97
   a=E[i]*M//1000;b=E[i+1]*M//1000
   off+=2*a+1
   xs=[(ceil(2*Q,j) if up else 2*Q//j) for j in range(2*a+1,2*b,2)]
   base*=int.from_bytes(b''.join(x.to_bytes(32,'little') for x in xs),'little')
   mass*=sum(xs)
  assert mass<2**256
  z=0;data=base.to_bytes((base.bit_length()+7)//8,'little')
  for j in range(0,len(data),32):
   R=D-(off+2*(j//32))*10**6
   if up:
    assert R>2*M*9800
    h=ceil(8*M*10**6*G[ceil(R*n,W)],R)
   elif R<=2*W:h=0
   else:h=8*M*10**6*f[R*n//W]//R
   z+=h*int.from_bytes(data[j:j+32],'little')
  err=ceil(11000000*len(p)*mass*Q,24*M*M)
  div=U*Q**(len(p)+1)*prod(factorial(v) for v in Counter(p).values())
  return ((-z if up else z)-err)*C[p]*10**12//div
 A=[sum(price(p) for p in C if len(p)==k) for k in range(6)]
 print('linear',A,sum(A))
 return sum(A)
def switch(T,M=1000000):
 Q=10**13
 H=array('Q',[0])
 for j in range(1,M+1):H.append(H[-1]+ceil(Q,j))
 def price(p):
  i,j,k=[ord(c)-97 for c in p]
  a,b,c,d,g,h=[E[u]*M//1000 for u in (i,i+1,j,j+1,k,k+1)]
  z=0
  for x in range(a,b):
   l=max(c,M-x-h-1)
   r=min(d,M-x-g)
   if r<=l:continue
   t=M-x-2
   assert t-r+1>0
   y=H[r-1]-H[l-1]+H[t-l]-H[t-r]
   z+=ceil(M*y,x*t)
  return ceil(z*T[p]*8002*10**12,1000*U*Q*prod(factorial(v) for v in Counter(p).values()))
 B=sum(price(p) for p in T)
 print('switch',B)
 return B
C=weights("aaaaa:436279352 aaaab:438426712 aaaac:399477052 aaaad:326931848 aaaae:242870441 aaaaf:269539432 aaaag:126549767 aaaah:88030678 aaaa:608375888 aaabb:375247011 aaabc:353709730 aaabd:298204095 aaabe:234363899 aaabf:157884730 aaabg:90543848 aaab:570288749 aaacc:294499782 aaacd:237527780 aaace:148078715 aaacf:92150041 aaacg:24350417 aaac:512221181 aaadd:160109686 aaade:86559102 aaadf:3656746 aaad:439675977 aaaee:46252730 aaae:355614570 aaaf:278623062 aaag:212661986 aaah:163616973 aaai:73625364 aaaj:6410145 aaa:721120018 aabbb:374313190 aabbc:298872285 aabbd:257882637 aabbe:180293702 aabbf:101651036 aabbg:39937536 aabb:506177498 aabcc:214269074 aabcd:181112271 aabce:102879127 aabcf:29415337 aabc:453914057 aabdd:110076403 aabde:32263453 aabd:387048710 aabe:304115931 aabf:227124423 aabg:169621378 aabh:86795025 aabi:35126826 aab:669621378 aaccc:159355656 aaccd:93124085 aacce:42156842 aacc:384902388 aacdd:40028774 aacd:322455106 aace:239675728 aacf:162684220 aacg:105181175 aach:56059167 aaci:25749320 aac:605181175 aadd:249909902 aade:167130524 aadf:93640588 aadg:62694458 aadh:45507143 aad:532635972 aaee:102073794 aaef:67075833 aaeg:22064185 aae:448574564 aaf:371583056 aag:314080012 aah:256576967 aai:179585459 aaj:98088110 aak:83914492 aal:46305897 aa:814080012 abbbb:340904084 abbbc:213387957 abbbd:201950934 abbbe:119095619 abbbf:57326622 abbb:458805121 abbcc:158523707 abbcd:112128464 abbce:56805503 abbc:397843952 abbdd:60149155 abbd:335396670 abbe:252617292 abbf:175625784 abbg:118648821 abbh:60619695 abbi:9377506 abb:618122739 abccc:113773122 abccd:43565654 abcc:320316409 abcdd:3876055 abcd:270956467 abce:189030637 abcf:111185580 abcg:65308022 abch:28214588 abc:553682536 abdd:206575682 abde:119046079 abdf:64450073 abdg:38986926 abd:481137332 abee:77893268 abef:45710470 abeg:11060654 abe:397075925 abf:320084417 abg:262581372 abh:205078328 abi:128086820 abj:69774732 abk:53593706 abl:14783512 ab:762581372 acccc:65699741 acccd:7708331 accc:260639598 accd:192374532 acce:123736885 accf:69809866 accg:31649863 acc:489242333 acdd:133233149 acde:64939914 acdf:30768762 acdg:12082046 acd:416697129 acee:32025967 acef:21603692 ace:332635722 acf:255644214 acg:198141169 ach:144828643 aci:91177965 acj:36272602 ac:698141169 addd:66468755 adde:25216307 add:344151925 ade:260090518 adf:184849796 adg:140625209 adh:104180518 adi:53280668 ad:625595966 aee:185531450 aef:131075032 aeg:49797429 aeh:4190518 ae:541534559 aff:6088119 afg:526082 af:464543050 ag:407040006 ah:349536961 ai:272545453 aj:189766075 ak:165494535 al:115938843 a:907040006 bbbbb:365717842 bbbbc:128228420 bbbbd:166056048 bbbbe:71434661 bbbb:391702729 bbbcc:106782796 bbbcd:61067524 bbbce:25423650 bbbc:323160051 bbbdd:6836242 bbbd:283898030 bbbe:197196629 bbbf:121594332 bbbg:62816822 bbbh:9121055 bbb:566624100 bbccc:60329925 bbccd:21508930 bbcc:248196566 bbcd:194990537 bbce:138385546 bbcf:59686941 bbcg:25434868 bbch:370010 bbc:502183897 bbdd:136210113 bbde:70961634 bbdf:35259559 bbdg:15279394 bbd:429638693 bbee:36217558 bbef:21268474 bbe:345577286 bbf:268585778 bbg:211608816 bbh:153579689 bbi:102337500 bbj:44025413 bbk:27844386 bb:711082733 bcccc:40508129 bccc:191083813 bccd:115126573 bcce:61373789 bccf:18311226 bccg:2876113 bcc:437743693 bcdd:48748022 bcde:17709017 bcd:365198490 bce:281990631 bcf:204145574 bcg:158268016 bch:116984064 bci:65428646 bcj:13087340 bc:646642530 bdd:299535676 bde:212006073 bdf:155659281 bdg:116917677 bdh:80526458 bdi:27531349 bd:574097326 bee:161350924 bef:106633036 beg:38793898 beh:4190518 be:490035919 bff:6941668 bf:413044411 bg:355541367 bh:298038322 bi:221046814 bj:138267436 bk:113995896 bl:50723172 b:855541367 cccc:105443693 cccd:37321706 ccce:6688014 ccc:373303490 ccd:312865874 cce:216696879 ccf:162769860 ccg:124609858 cch:88769476 cci:37897297 cc:582202327 cdd:253724492 cde:170471462 cdf:121977970 cdg:90012797 cdh:52681879 cd:509657123 cee:134494553 cef:84511013 ceg:28163454 ce:425595716 cff:6028842 cf:348604208 cg:291101163 ch:233598119 ci:156606611 cj:73827233 ck:11379950 c:791101163 ddd:228110482 dde:130747855 ddf:89458422 ddg:62901508 ddh:20784800 dd:437111919 dee:100809793 def:59171779 deg:17326600 de:353050512 dff:6028842 df:276059004 dg:218555960 dh:161052915 di:80812017 dj:1282029 d:718555960 eee:64452979 eef:35552814 ee:268989105 ef:191997597 eg:77530673 eh:8381036 e:634494553 ff:12116961 fg:526082 f:557503045 g:500000000 h:442496955 i:365505447 j:282726069 k:258454529 l:208898837 :1000000000")
T=run(C)
print('net',sieve(C)-switch(T))

END_C08
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.C89N08
open Finset Real
variable {N : ℕ}

def mainRate : ℝ := (26114365888567 - 34840863605094 + 17790559296543 -
    5302182403993 + 612279199687 - 68731779656) / 10^12
def switchRate : ℝ := 3291293331492 / 10^12

theorem model_arithmetic :
    mainRate = 4.305426596054 ∧ switchRate = 3.291293331492 ∧
    mainRate - switchRate = 1.014133264562 := by
  norm_num [mainRate, switchRate]

#print axioms model_arithmetic
def firstBook : List ℕ := [
  907040007, 855541368, 791101164, 718555961, 634494554, 557503046, 500000001, 442496956,
  365505448, 282726070, 258454530, 208898838, 0]
def secondBook : List ℕ := [
  814080012, 762581372, 698141169, 625595966, 541534559, 464543050, 407040006, 349536961, 272545453, 189766075, 165494535, 115938843, 0,
  0, 711082733, 646642530, 574097326, 490035919, 413044411, 355541367, 298038322, 221046814, 138267436, 113995896, 50723172, 0,
  0, 0, 582202327, 509657123, 425595716, 348604208, 291101163, 233598119, 156606611, 73827233, 11379950, 0, 0,
  0, 0, 0, 437111919, 353050512, 276059004, 218555960, 161052915, 80812017, 1282029, 0, 0, 0,
  0, 0, 0, 0, 268989105, 191997597, 77530673, 8381036, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 12116961, 526082, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def higherBook : List (List ℕ × ℕ) := [
  ([0, 0, 0, 0, 0], 436279353), ([0, 0, 0, 0, 1], 438426713), ([0, 0, 0, 0, 2], 399477053),
  ([0, 0, 0, 0, 3], 326931849), ([0, 0, 0, 0, 4], 242870442), ([0, 0, 0, 0, 5], 269539433),
  ([0, 0, 0, 0, 6], 126549768), ([0, 0, 0, 0, 7], 88030679), ([0, 0, 0, 0], 608375888),
  ([0, 0, 0, 1, 1], 375247012), ([0, 0, 0, 1, 2], 353709731), ([0, 0, 0, 1, 3], 298204096),
  ([0, 0, 0, 1, 4], 234363900), ([0, 0, 0, 1, 5], 157884731), ([0, 0, 0, 1, 6], 90543849),
  ([0, 0, 0, 1], 570288749), ([0, 0, 0, 2, 2], 294499783), ([0, 0, 0, 2, 3], 237527781),
  ([0, 0, 0, 2, 4], 148078716), ([0, 0, 0, 2, 5], 92150042), ([0, 0, 0, 2, 6], 24350418),
  ([0, 0, 0, 2], 512221181), ([0, 0, 0, 3, 3], 160109687), ([0, 0, 0, 3, 4], 86559103),
  ([0, 0, 0, 3, 5], 3656747), ([0, 0, 0, 3], 439675977), ([0, 0, 0, 4, 4], 46252731),
  ([0, 0, 0, 4], 355614570), ([0, 0, 0, 5], 278623062), ([0, 0, 0, 6], 212661986),
  ([0, 0, 0, 7], 163616973), ([0, 0, 0, 8], 73625364), ([0, 0, 0, 9], 6410145),
  ([0, 0, 0], 721120019), ([0, 0, 1, 1, 1], 374313191), ([0, 0, 1, 1, 2], 298872286),
  ([0, 0, 1, 1, 3], 257882638), ([0, 0, 1, 1, 4], 180293703), ([0, 0, 1, 1, 5], 101651037),
  ([0, 0, 1, 1, 6], 39937537), ([0, 0, 1, 1], 506177498), ([0, 0, 1, 2, 2], 214269075),
  ([0, 0, 1, 2, 3], 181112272), ([0, 0, 1, 2, 4], 102879128), ([0, 0, 1, 2, 5], 29415338),
  ([0, 0, 1, 2], 453914057), ([0, 0, 1, 3, 3], 110076404), ([0, 0, 1, 3, 4], 32263454),
  ([0, 0, 1, 3], 387048710), ([0, 0, 1, 4], 304115931), ([0, 0, 1, 5], 227124423),
  ([0, 0, 1, 6], 169621378), ([0, 0, 1, 7], 86795025), ([0, 0, 1, 8], 35126826),
  ([0, 0, 1], 669621379), ([0, 0, 2, 2, 2], 159355657), ([0, 0, 2, 2, 3], 93124086),
  ([0, 0, 2, 2, 4], 42156843), ([0, 0, 2, 2], 384902388), ([0, 0, 2, 3, 3], 40028775),
  ([0, 0, 2, 3], 322455106), ([0, 0, 2, 4], 239675728), ([0, 0, 2, 5], 162684220),
  ([0, 0, 2, 6], 105181175), ([0, 0, 2, 7], 56059167), ([0, 0, 2, 8], 25749320),
  ([0, 0, 2], 605181176), ([0, 0, 3, 3], 249909902), ([0, 0, 3, 4], 167130524),
  ([0, 0, 3, 5], 93640588), ([0, 0, 3, 6], 62694458), ([0, 0, 3, 7], 45507143),
  ([0, 0, 3], 532635973), ([0, 0, 4, 4], 102073794), ([0, 0, 4, 5], 67075833),
  ([0, 0, 4, 6], 22064185), ([0, 0, 4], 448574565), ([0, 0, 5], 371583057),
  ([0, 0, 6], 314080013), ([0, 0, 7], 256576968), ([0, 0, 8], 179585460),
  ([0, 0, 9], 98088111), ([0, 0, 10], 83914493), ([0, 0, 11], 46305898),
  ([0, 1, 1, 1, 1], 340904085), ([0, 1, 1, 1, 2], 213387958), ([0, 1, 1, 1, 3], 201950935),
  ([0, 1, 1, 1, 4], 119095620), ([0, 1, 1, 1, 5], 57326623), ([0, 1, 1, 1], 458805121),
  ([0, 1, 1, 2, 2], 158523708), ([0, 1, 1, 2, 3], 112128465), ([0, 1, 1, 2, 4], 56805504),
  ([0, 1, 1, 2], 397843952), ([0, 1, 1, 3, 3], 60149156), ([0, 1, 1, 3], 335396670),
  ([0, 1, 1, 4], 252617292), ([0, 1, 1, 5], 175625784), ([0, 1, 1, 6], 118648821),
  ([0, 1, 1, 7], 60619695), ([0, 1, 1, 8], 9377506), ([0, 1, 1], 618122740),
  ([0, 1, 2, 2, 2], 113773123), ([0, 1, 2, 2, 3], 43565655), ([0, 1, 2, 2], 320316409),
  ([0, 1, 2, 3, 3], 3876056), ([0, 1, 2, 3], 270956467), ([0, 1, 2, 4], 189030637),
  ([0, 1, 2, 5], 111185580), ([0, 1, 2, 6], 65308022), ([0, 1, 2, 7], 28214588),
  ([0, 1, 2], 553682537), ([0, 1, 3, 3], 206575682), ([0, 1, 3, 4], 119046079),
  ([0, 1, 3, 5], 64450073), ([0, 1, 3, 6], 38986926), ([0, 1, 3], 481137333),
  ([0, 1, 4, 4], 77893268), ([0, 1, 4, 5], 45710470), ([0, 1, 4, 6], 11060654),
  ([0, 1, 4], 397075926), ([0, 1, 5], 320084418), ([0, 1, 6], 262581373),
  ([0, 1, 7], 205078329), ([0, 1, 8], 128086821), ([0, 1, 9], 69774733),
  ([0, 1, 10], 53593707), ([0, 1, 11], 14783513), ([0, 2, 2, 2, 2], 65699742),
  ([0, 2, 2, 2, 3], 7708332), ([0, 2, 2, 2], 260639598), ([0, 2, 2, 3], 192374532),
  ([0, 2, 2, 4], 123736885), ([0, 2, 2, 5], 69809866), ([0, 2, 2, 6], 31649863),
  ([0, 2, 2], 489242334), ([0, 2, 3, 3], 133233149), ([0, 2, 3, 4], 64939914),
  ([0, 2, 3, 5], 30768762), ([0, 2, 3, 6], 12082046), ([0, 2, 3], 416697130),
  ([0, 2, 4, 4], 32025967), ([0, 2, 4, 5], 21603692), ([0, 2, 4], 332635723),
  ([0, 2, 5], 255644215), ([0, 2, 6], 198141170), ([0, 2, 7], 144828644),
  ([0, 2, 8], 91177966), ([0, 2, 9], 36272603), ([0, 3, 3, 3], 66468755),
  ([0, 3, 3, 4], 25216307), ([0, 3, 3], 344151926), ([0, 3, 4], 260090519),
  ([0, 3, 5], 184849797), ([0, 3, 6], 140625210), ([0, 3, 7], 104180519),
  ([0, 3, 8], 53280669), ([0, 4, 4], 185531451), ([0, 4, 5], 131075033),
  ([0, 4, 6], 49797430), ([0, 4, 7], 4190519), ([0, 5, 5], 6088120),
  ([0, 5, 6], 526083), ([1, 1, 1, 1, 1], 365717843), ([1, 1, 1, 1, 2], 128228421),
  ([1, 1, 1, 1, 3], 166056049), ([1, 1, 1, 1, 4], 71434662), ([1, 1, 1, 1], 391702729),
  ([1, 1, 1, 2, 2], 106782797), ([1, 1, 1, 2, 3], 61067525), ([1, 1, 1, 2, 4], 25423651),
  ([1, 1, 1, 2], 323160051), ([1, 1, 1, 3, 3], 6836243), ([1, 1, 1, 3], 283898030),
  ([1, 1, 1, 4], 197196629), ([1, 1, 1, 5], 121594332), ([1, 1, 1, 6], 62816822),
  ([1, 1, 1, 7], 9121055), ([1, 1, 1], 566624101), ([1, 1, 2, 2, 2], 60329926),
  ([1, 1, 2, 2, 3], 21508931), ([1, 1, 2, 2], 248196566), ([1, 1, 2, 3], 194990537),
  ([1, 1, 2, 4], 138385546), ([1, 1, 2, 5], 59686941), ([1, 1, 2, 6], 25434868),
  ([1, 1, 2, 7], 370010), ([1, 1, 2], 502183898), ([1, 1, 3, 3], 136210113),
  ([1, 1, 3, 4], 70961634), ([1, 1, 3, 5], 35259559), ([1, 1, 3, 6], 15279394),
  ([1, 1, 3], 429638694), ([1, 1, 4, 4], 36217558), ([1, 1, 4, 5], 21268474),
  ([1, 1, 4], 345577287), ([1, 1, 5], 268585779), ([1, 1, 6], 211608817),
  ([1, 1, 7], 153579690), ([1, 1, 8], 102337501), ([1, 1, 9], 44025414),
  ([1, 1, 10], 27844387), ([1, 2, 2, 2, 2], 40508130), ([1, 2, 2, 2], 191083813),
  ([1, 2, 2, 3], 115126573), ([1, 2, 2, 4], 61373789), ([1, 2, 2, 5], 18311226),
  ([1, 2, 2, 6], 2876113), ([1, 2, 2], 437743694), ([1, 2, 3, 3], 48748022),
  ([1, 2, 3, 4], 17709017), ([1, 2, 3], 365198491), ([1, 2, 4], 281990632),
  ([1, 2, 5], 204145575), ([1, 2, 6], 158268017), ([1, 2, 7], 116984065),
  ([1, 2, 8], 65428647), ([1, 2, 9], 13087341), ([1, 3, 3], 299535677),
  ([1, 3, 4], 212006074), ([1, 3, 5], 155659282), ([1, 3, 6], 116917678),
  ([1, 3, 7], 80526459), ([1, 3, 8], 27531350), ([1, 4, 4], 161350925),
  ([1, 4, 5], 106633037), ([1, 4, 6], 38793899), ([1, 4, 7], 4190519),
  ([1, 5, 5], 6941669), ([2, 2, 2, 2], 105443693), ([2, 2, 2, 3], 37321706),
  ([2, 2, 2, 4], 6688014), ([2, 2, 2], 373303491), ([2, 2, 3], 312865875),
  ([2, 2, 4], 216696880), ([2, 2, 5], 162769861), ([2, 2, 6], 124609859),
  ([2, 2, 7], 88769477), ([2, 2, 8], 37897298), ([2, 3, 3], 253724493),
  ([2, 3, 4], 170471463), ([2, 3, 5], 121977971), ([2, 3, 6], 90012798),
  ([2, 3, 7], 52681880), ([2, 4, 4], 134494554), ([2, 4, 5], 84511014),
  ([2, 4, 6], 28163455), ([2, 5, 5], 6028843), ([3, 3, 3], 228110483),
  ([3, 3, 4], 130747856), ([3, 3, 5], 89458423), ([3, 3, 6], 62901509),
  ([3, 3, 7], 20784801), ([3, 4, 4], 100809794), ([3, 4, 5], 59171780),
  ([3, 4, 6], 17326601), ([3, 5, 5], 6028843), ([4, 4, 4], 64452980),
  ([4, 4, 5], 35552815)]

/-- Zero-based log bands. The final band runs up to 1. -/
def edges : List ℕ := [58,78,100,125,150,180,210,240,270,300,320,334]
def label (N q : ℕ) : ℕ :=
  min 12 (edges.filter fun a => (a:ℝ) ≤ 1000 * V04.size N q).length

def tags (N m : ℕ) : List ℕ :=
  (m.primeFactorsList.map (label N)).insertionSort (· ≤ ·)

def kept (N m : ℕ) : Prop :=
  1 < m ∧ 0.999999 < V04.size N m ∧ V04.size N m < 1 ∧
    ∀ q ∈ m.primeFactorsList, 0.043 ≤ V04.size N q

def oneFee (a : ℕ) := firstBook.getD a 0
def twoFee (a b : ℕ) := secondBook.getD (13*a+b) 0
def fee : List ℕ → ℕ
  | [] => 1000000000
  | [a] => oneFee a
  | [a,b] => twoFee a b
  | w => (higherBook.lookup w).getD 0

def atRank (k : ℕ) (w : List ℕ) : ℕ := ((w.sublistsLen k).map fee).sum

def units : List ℕ → ℤ
  | [] => 1000000000
  | [a] => 1000000000 - (oneFee a:ℤ)
  | [a,b] => 1000000000 - (oneFee a:ℤ) - (oneFee b:ℤ) + twoFee a b
  | w => 1000000000 - (atRank 1 w:ℤ) + atRank 2 w - atRank 3 w +
      atRank 4 w - atRank 5 w

def value (N m : ℕ) : ℝ :=
  if kept N m then (units (tags N m) : ℝ) / 1000000000 else 0

theorem pair_check : ∀ i ∈ range 13, ∀ j ∈ range 13,
    twoFee i j ≤ oneFee i + oneFee j := by decide +kernel

theorem short_cap {N m : ℕ} (hl : m.primeFactorsList.length ≤ 2) :
    value N m ≤ 1 := by
  have hb : ∀ i ∈ tags N m, i ∈ range 13 := by
    intro i hi
    rw [tags, List.mem_insertionSort] at hi
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hi
    exact mem_range.mpr (lt_of_le_of_lt (min_le_left _ _) (by decide : 12 < 13))
  have hs : (tags N m).length ≤ 2 := by simpa [tags] using hl
  have hu : units (tags N m) ≤ 1000000000 := by
    generalize tags N m = w at *
    match w with
    | [] => exact le_rfl
    | [a] => rw [units]; omega
    | [a,b] =>
      have h := pair_check a (hb _ (by simp)) b (hb _ (by simp))
      rw [units]
      omega
    | _::_::_::_ => simp at hs
  unfold value
  split
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000000000), one_mul]
    exact_mod_cast hu
  norm_num

theorem short_two {m : ℕ} (hm : 1 < m) (hl : m.primeFactorsList.length ≤ 2) :
    Two m := by
  have hp := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have hq : ∀ q ∈ m.primeFactorsList, Nat.Prime q :=
    fun _ h => Nat.prime_of_mem_primeFactorsList h
  generalize m.primeFactorsList = w at hp hq hl
  match w with
  | [] => simp at hp; omega
  | [q] =>
    simp at hp
    exact Or.inl (hp ▸ hq q (by simp))
  | [q,r] =>
    simp at hp
    have pq := hq q (by simp)
    have pr := hq r (by simp)
    rcases le_total q r with h|h
    · exact Or.inr ⟨q,r,pq,pr,h,hp.symm⟩
    exact Or.inr ⟨r,q,pr,pq,h,hp.symm.trans (Nat.mul_comm _ _)⟩
  | _::_::_::_ => simp at hl

def linear (N : ℕ) := signed N (value N)
def tripleAt (N m : ℕ) : ℝ :=
  if m.primeFactorsList.length = 3 then max (value N m) 0 else 0
def higherAt (N m : ℕ) : ℝ :=
  if 4 ≤ m.primeFactorsList.length then max (value N m) 0 else 0
def triples (N : ℕ) := signed N (tripleAt N)
def spill (N : ℕ) := signed N (higherAt N)

theorem pointwise (N m : ℕ) :
    value N m - tripleAt N m - higherAt N m ≤ if Two m then (1:ℝ) else 0 := by
  rw [tripleAt,higherAt]
  by_cases hs : m.primeFactorsList.length ≤ 2
  · rw [ite_eq_right (by omega : m.primeFactorsList.length ≠ 3),
        ite_eq_right (by omega : ¬ 4 ≤ m.primeFactorsList.length),sub_zero,sub_zero]
    by_cases h : kept N m
    · rw [ite_eq_left (short_two h.1 hs)]
      exact short_cap hs
    rw [value,ite_eq_right h]
    split <;> norm_num
  have h := le_max_left (value N m) 0
  rcases eq_or_lt_of_le (show 3 ≤ m.primeFactorsList.length by omega) with he|he
  · rw [ite_eq_left he.symm,ite_eq_right (by omega : ¬ 4 ≤ m.primeFactorsList.length)]
    split <;> linarith only [h]
  rw [ite_eq_right (by omega : m.primeFactorsList.length ≠ 3),
    ite_eq_left (show 4 ≤ m.primeFactorsList.length by omega)]
  split <;> linarith only [h]

theorem transfer (N : ℕ) : linear N - triples N - spill N ≤ (D12 N : ℝ) := by
  unfold linear triples spill signed D12
  rw [← sum_sub_distrib,← sum_sub_distrib]
  have h := sum_le_sum (s:=primes N) fun p _ => pointwise N (N-p)
  rwa [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h

#print axioms pair_check
#print axioms short_two
#print axioms transfer

/-! An unconditional application to the two large prime factors.
Use five short intervals for the smaller prime and the switched sieve
above .49998 for the larger one. Both equal and unequal primes are counted. -/
open C86N05 (strip W strip_mass rem)
open A88N05 (abovePrimes survivors)
open V04 (size)

def harmonic (N : ℕ) (a b : ℝ) := ∑ q ∈ strip N a b, (q:ℝ)⁻¹

theorem segment (hn : threshold ≤ N) {a b : ℝ} (ha : 0.10 ≤ a) (hb : a ≤ b) :
    a * harmonic N a b ≤ b-a+1/10^14 := by
  rw [harmonic,mul_sum]
  refine le_trans (sum_le_sum ?_) (strip_mass hn ha hb)
  intro r hr
  rw [W,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mem_filter.mp hr).2.1 (by positivity)

theorem pieces (N : ℕ) (a b c : ℝ) :
    harmonic N a c ≤ harmonic N a b + harmonic N b c := by
  have h : strip N a c ⊆ strip N a b ∪ strip N b c := by
    intro q hq
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hq
    rcases le_total (size N q) b with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  unfold harmonic
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans ?_
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem mass (hn : threshold ≤ N) : harmonic N 0.47 0.5 ≤ 0.06227 := by
  linarith only [segment hn (a:=0.47) (b:=0.476) (by norm_num) (by norm_num),
    segment hn (a:=0.476) (b:=0.482) (by norm_num) (by norm_num),
    segment hn (a:=0.482) (b:=0.488) (by norm_num) (by norm_num),
    segment hn (a:=0.488) (b:=0.494) (by norm_num) (by norm_num),
    segment hn (a:=0.494) (b:=0.5) (by norm_num) (by norm_num),
    pieces N 0.47 0.476 0.5, pieces N 0.476 0.482 0.5,
    pieces N 0.482 0.488 0.5, pieces N 0.488 0.494 0.5]

def wide (N : ℕ) := survivors (strip N 0.47 0.5) (abovePrimes N 0.49998) N

theorem switched (hn : threshold ≤ N) (he : Even N) :
    ((wide N).card:ℝ) ≤ 0.9967 * H N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hr : A88N05.Rough (strip N 0.47 0.5) N := by
    intro r hr
    obtain ⟨hp,h,_⟩ := mem_filter.mp hr
    have pr := (mem_filter.mp hp).2
    refine ⟨pr.one_lt,fun q hq => ?_⟩
    have e := pr.dvd_iff_eq (Nat.mem_primeFactors.mp hq).1.ne_one
    have hqr := e.mp (Nat.mem_primeFactors.mp hq).2.1
    subst q
    rw [← log_le_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pr.pos), log_rpow hN]
    linarith only [(le_div_iff₀ hl).mp h,hl]
  have hc := A88N05.price_above _ hn he hr (a:=0.49998) (by norm_num)
  have hu := mass hn
  unfold harmonic at hu
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le)
  linarith only [hu]

theorem cover (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ primes N)
    (hb : Bad 0.887 (N-p)) (ht : Sector.tiny N < ((N-p:ℕ):ℝ)) :
    p ∈ (wide N).image (rem N) := by
  obtain ⟨r,q,pr,pq,hrq,hm,h⟩ := hb
  obtain ⟨hp',pp⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hp'
  have hp0 := pp.pos
  have hmN : r*q < N := by omega
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h1 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have h2 : 0 < (q:ℝ) := Nat.cast_pos.mpr pq.pos
  have hx := log_lt_log (rpow_pos_of_pos h2 _) h
  rw [log_rpow h2] at hx
  have hy := log_le_log h1 (Nat.cast_le.mpr hrq)
  have hu := log_lt_log (mul_pos h1 h2) (show (r:ℝ)*q < N by exact_mod_cast hmN)
  rw [log_mul h1.ne' h2.ne'] at hu
  rw [Sector.tiny, hm, Nat.cast_mul] at ht
  have hv := log_lt_log (div_pos hN (by positivity)) ht
  rw [log_div hN.ne' (by positivity),log_pow,log_mul h1.ne' h2.ne'] at hv
  push_cast at hv
  have hh := Sector.log_cut (Sector.at_tower hn)
  have hmin : 0.47 ≤ size N r := (le_div_iff₀ hl).mpr (by linarith only [hx,hv,hh,hl])
  have hmax : size N r ≤ 0.5 := (div_le_iff₀ hl).mpr (by linarith only [hy,hu])
  have htq : (N:ℝ)^(0.49998:ℝ) < (q:ℝ) := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) h2,log_rpow hN]
    linarith only [hy,hv,hh,hl]
  have hr : r ∈ primes N := mem_filter.mpr ⟨mem_range.mpr
    ((Nat.le_mul_of_pos_right _ pq.pos).trans_lt hmN),pr⟩
  have hq : q ≤ N := (Nat.le_mul_of_pos_left _ pr.pos).trans hmN.le
  have eq : rem N (r,q) = p := by change N-r*q = p; omega
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨?_,eq.symm ▸ pp⟩,eq⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hmin,hmax⟩,
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hq),pq,htq⟩⟩,hmN.le⟩

#print axioms switched
#print axioms cover

/-- Unconditional cost of the excluded sector, including squares. -/
theorem wedge_bound (hn : threshold ≤ N) (he : Even N) :
    (B 0.887 N : ℝ) ≤ 0.996701 * H N := by
  let s := (primes N).filter fun p => Bad 0.887 (N-p)
  let t := (wide N).image (rem N)
  let u := s \ t
  have small (p : ℕ) (hp : p ∈ u) : p < N ∧ ((N-p:ℕ):ℝ) ≤ Sector.tiny N := by
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hs
    exact ⟨mem_range.mp (mem_filter.mp ha).1,le_of_not_gt fun h => ht (cover hn ha hb h)⟩
  have hc : u.card ≤ (Icc 1 ⌊Sector.tiny N⌋₊).card := by
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨hl,hu⟩ := small p hp
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt hl,Nat.le_floor hu⟩
    intro p hp q hq eq
    have := (small p hp).1
    have := (small q hq).1
    change N-p=N-q at eq
    omega
  rw [Nat.card_Icc] at hc
  have hsum : s.card ≤ (wide N).card + ⌊Sector.tiny N⌋₊ := by
    have hx : t.card ≤ (wide N).card := card_image_le
    have hy := card_le_card (show s ⊆ t ∪ u from by
      intro p hp
      by_cases ht : p ∈ t
      · exact mem_union_left _ ht
      exact mem_union_right _ (mem_sdiff.mpr ⟨hp,ht⟩))
    have hz := card_union_le t u
    omega
  have hfloor := (Nat.floor_le (show 0 ≤ Sector.tiny N by unfold Sector.tiny; positivity)).trans
    (Sector.tiny_bound hn)
  change (s.card:ℝ) ≤ _
  have h := Nat.cast_le (α:=ℝ) |>.mpr hsum
  rw [Nat.cast_add] at h
  linarith only [h,hfloor,switched hn he,P13.hpos (above hn)]

theorem wedge_discount (hn : threshold ≤ N) (he : Even N) :
    (D12 N:ℝ) - 0.996701 * H N ≤ (D 0.887 N:ℝ) := by
  rw [P01.split 0.887 N,Nat.cast_add]
  linarith only [wedge_bound hn he]

theorem count887 (hn : threshold ≤ N) (he : Even N) (hd : H N < (D12 N:ℝ)) :
    0.003299 * H N < (D 0.887 N:ℝ) := by
  linarith only [wedge_discount hn he,hd]

/-- The three actual debits are kept visibly separate. In particular
no continuum integral has been substituted for a finite count. -/
def linearLoss (N : ℕ) := mainRate * H N - linear N
def switchLoss (N : ℕ) := triples N - switchRate * H N
def unpaid (N : ℕ) := linearLoss N + switchLoss N + spill N

theorem chen (N : ℕ) :
    1.014133264562 * H N ≤ (D12 N:ℝ) + unpaid N := by
  unfold unpaid linearLoss switchLoss mainRate switchRate
  linarith only [transfer N]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    0.017432264562 * H N ≤ (D 0.887 N:ℝ) + unpaid N := by
  linarith only [chen N,wedge_discount hn he]

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : unpaid N < 0.014133264562 * H N) :
    H N < (D12 N:ℝ) ∧ 0.003299 * H N < (D 0.887 N:ℝ) := by
  exact ⟨by linarith only [chen N,h],by linarith only [combined hn he,h]⟩

#print axioms wedge_bound
#print axioms wedge_discount
#print axioms count887
#print axioms chen
#print axioms combined
#print axioms sufficient
end Article169.C89N08
