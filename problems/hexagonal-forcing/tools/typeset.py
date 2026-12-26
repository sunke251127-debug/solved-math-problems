"""Build the Chinese PDF from 论文.md. Windows, Python, reportlab, fontTools, matplotlib.
Optional environment variables: REPORTLAB_SITE, FONT_DIR, GRAPH_DOC (alternate stem).
"""
from __future__ import annotations
import os, sys, re, csv, json, html, hashlib
from pathlib import Path
from functools import lru_cache
from itertools import combinations
from dataclasses import dataclass
from io import BytesIO

BASE = Path(__file__).resolve().parents[1]
SRC = os.environ.get("GRAPH_DOC", "论文")
TEXT = (BASE/(SRC + ".md")).read_text(encoding="utf-8")
PAGES = TEXT.split("<!--page-->")
TEMP = BASE / "tmp" / "pdfs"
TEMP.mkdir(exist_ok=True, parents=True)
OUT = BASE / "output" / "pdf"
OUT.mkdir(exist_ok=True, parents=True)
FIG = BASE/"figures"
FIG.mkdir(exist_ok=True)
FONTS = Path(os.environ.get("FONT_DIR","C:/Windows/Fonts"))
PDF = OUT/("六角系统中最大独立集强迫数的精确极值.pdf" if SRC=="论文" else SRC+".pdf")

if os.environ.get("REPORTLAB_SITE"):
    sys.path.append(os.environ["REPORTLAB_SITE"])
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from fontTools import subset
from fontTools.ttLib import TTFont as Font
from fontTools.varLib.instancer import instantiateVariableFont
import matplotlib as mpl
from matplotlib.mathtext import MathTextParser
from matplotlib.font_manager import FontProperties

W, H = A4
X = 52
TW = W-2*X
INK = "#172C36"
DEEP = "#103746"
ACCENT = "#00695F"
ALT = "#97421C"
SOFT = "#53676F"
LINE = "#B7C9C9"
E1 = "#EDF5F3"
E2 = "#F4F7F7"
PAPER = "#FFFFFF"
TITLE = TEXT.splitlines()[0][2:]
EXTRA = "集合与图论研究札记反例与证明独立集的强迫数十阶极大最大含顶点个图顶点分类（）（a）（b）极大集最大集　　0123456789年月日年第页可扩充＋△·章·版草稿课程论文参考文献，。上界下界顶点间邻接路径选中未选中大小恰为至多形"
EXTRA += "小单元大可从最少反例删去一格得到延长另六种源端汇共享位置仅空型取任意零接触格短界线外扩每次出现计数处第类核心周围中间未第段旧猜想精确值边基其两组"
chars = ''.join(sorted(set(TEXT + EXTRA + ''.join(chr(i) for i in range(32,127)))))
def face(alias, name, weight):
    h = hashlib.sha256((chars+alias+str(weight)).encode()).hexdigest()[:10]
    path = TEMP/(alias+h+".ttf")
    if not path.exists():
        font = Font(FONTS/name)
        op=subset.Options()
        op.layout_features=[]
        op.name_IDs=[0,1,2,3,4,5,6,13,14,16,17]
        sub = subset.Subsetter(options=op)
        sub.populate(text=chars)
        sub.subset(font)
        if "fvar" in font:
            font = instantiateVariableFont(font,{"wght":weight},inplace=True)
        # Distinct PS names are needed for the two weights in some PDF readers.
        for r in font["name"].names:
            if r.nameID==6:
                r.string=("MIS"+alias).encode(r.getEncoding())
        font.save(path)
    fm.registerFont(TTFont(alias,str(path)))
face("Serif","NotoSerifSC-VF.ttf",450)
face("Sans","NotoSansSC-VF.ttf",470)
face("Bold","NotoSansSC-VF.ttf",690)
fm.registerFont(TTFont("Roman",str(FONTS/"times.ttf")))
fm.registerFont(TTFont("Strong",str(FONTS/"timesbd.ttf")))
mpl.rcParams["mathtext.fontset"]="stix"
parser = MathTextParser("path")
@lru_cache(maxsize=None)
def parsed(s,size):
    return parser.parse("$"+s+"$",72,prop=FontProperties(size=size))

@lru_cache(maxsize=None)
def mfname(path):
    name="Eq"+str(Path(path).stem).replace('-','')
    fm.registerFont(TTFont(name,str(path)))
    return name

def col(x):return HexColor(x)

def text(can,x,y,t,f,size,clr=INK,align="left"):
    if not can:return
    if not t:return
    absent = {u for u in t if ord(u) not in fm.getFont(f).face.charToGlyph}
    if absent:
        raise ValueError((absent, t, f))
    can.setFont(f,size)
    can.setFillColor(col(clr))
    {"left":can.drawString,"center":can.drawCentredString,"right":can.drawRightString}[align](x,y,t)

def rule(c,x,y,x2,y2,color=LINE,width=.6):
    if not c:return
    c.setStrokeColor(col(color));c.setLineWidth(width)
    c.line(x,y,x2,y2)

def fill(c,x,y,w,h,color):
    if not c:return
    c.setFillColor(col(color));c.rect(x,y,w,h,stroke=0,fill=1)

def math(c,x,y,s,sz,color):
    a=parsed(s,sz)
    if c:
        for glyph in a.glyphs:
            ft,fs,ch = glyph[:3]
            u,v = glyph[-2:]
            text(c,x+u,y+v,chr(ch),mfname(ft.fname),fs,color)
        for u,v,w,h in a.rects:fill(c,x+u,y+v,w,h,color)
    return float(a.width)

@dataclass
class Unit:
    s:str
    f:str
    z:float
    w:float
    c:str
    url:str=""
    @property
    def blank(self):return self.s in (" ", "　")
    def draw(self,can,x,y):
        if self.f=="math":math(can,x,y-.65,self.s,self.z,self.c)
        else:text(can,x,y,self.s,self.f,self.z,self.c)
        if self.url and can:
            can.linkURL(self.url,(x,y-2,x+self.w,y+self.z),relative=0,thickness=0)

def units(s,sz,base="Serif",color=INK):
    out=[]
    for t in re.split(r'(\$[^\n$]+\$|\*\*[^*]+\*\*|\[[^\]]+\]\(https://[^)]+\))',s):
        if not t:continue
        if t.startswith("$"):
            expr=t[1:-1]
            size=round(sz*1.083,2)
            out.append(Unit(expr,"math",size,math(None,0,0,expr,size,color)+.45,color))
            continue
        url=""
        strong=t.startswith("**")
        cl=ACCENT if strong else color
        if strong:t=t[2:-2]
        link=re.match(r'^\[([^]]+)\]\((https://[^)]+)\)',t)
        if link:t,url=link.groups();cl=ACCENT
        for word in re.findall(r'\[\d\]|[a-zA-Z0-9αₚ]+(?:[.,\-/:][a-zA-Z0-9αₚ]+)*|.',t):
            latin=(word[0].isascii() or word[0]=="α") and base=='Serif' and not strong and "ₚ" not in word
            font="Bold" if strong else ("Roman" if latin else base)
            if "ₚ" in word:
                out.append(Unit("W_p","math",sz,math(None,0,0,"W_p",sz,cl)+.6,cl,url))
                continue
            fsize = sz*(1.06 if latin else 1)
            w=fm.stringWidth(word,font,fsize)
            out.append(Unit(word,font,fsize,w,cl,url))
    return out

def length(u):return sum(v.w for v in u)
def lines(words,w):
    cur=[]
    for token in words:
        if token.blank and not cur:continue
        if cur and length(cur)+token.w>w+.04:
            carry=[]
            while len(cur)>1 and (cur[-1].blank or cur[-1].s in "“（《【「〈『("):
                b=cur.pop()
                if not b.blank:carry.insert(0,b)
            if token.s in "）”】。，！、？：」》〉』.,)" and len(cur)>1:
                carry.insert(0,cur.pop())
            while cur and cur[-1].blank:cur.pop()
            if cur:yield cur
            cur=carry
        if not (token.blank and not cur):cur.append(token)
    if cur:yield cur

def compose(c,x,y,items,w,justify=False,align="left"):
    span=length(items)
    if align=="center":x+=(w-span)/2
    if align=="right":x+=w-span
    skips=[i for i in range(len(items)-1) if not(items[i].blank or items[i+1].blank)]
    add=min(1.7,max(0,(w-span)/max(1,len(skips)))) if justify else 0
    if span>w+0.6:
        raise ValueError(("too wide",span,w,items))
    for i,u in enumerate(items):
        u.draw(c,x,y)
        x+=u.w+(add if i in skips else 0)

def para(c,txt,y,sz,leading,pad=8,ref=False,font="Serif",color=INK):
    indent=16 if ref else 0
    if ref:
        marker,txt=txt.split(" ",1)
        text(c,X,y-sz,marker,"Strong",sz,ACCENT)
    rows=list(lines(units(txt,sz,font,color),TW-indent))
    for j,row in enumerate(rows):
        compose(c,X+indent,y-sz,row,TW-indent,not ref and j+1<len(rows))
        y-=leading
    return y-pad

def table(c,t,y,sz,spacing):
    data=[[x.strip() for x in row.strip().strip('|').split('|')] for row in t.splitlines()]
    data.pop(1)
    nc=len(data[0])
    props=[1/nc]*nc
    if nc==13:props=[.088]+[.076]*12
    if nc==4:props=[.16,.40,.26,.18]
    if data[0][0]=="黑点":props=[.25]*4
    if data[0][0]=="面数":props=[.125,.25,.24,.20,.185]
    if data[0][0]=="类型":props=[.14,.21,.22,.43]
    if data[0][0]=="区域种类":props=[.24,.24,.26,.26]
    if data[0][0]=="强迫数":props=[.13,.135,.195,.204,.336]
    if data[0][0]=="编号":props=[.105,.145,.17,.145,.435]
    if data[0][0]=="$i$":props=[.2]*5
    if data[0][0]=="参数":props=[.08,.08,.176,.14,.125,.399]
    if data[0][0]=="方向":props=[.19,.24,.31,.26]
    if data[0][0]=="前一格":props=[.17,.17,.41,.25]
    if data[0][0]=="统计量":props=[.17,.17,.22,.44]
    if data[0][0]=="强迫数区间":props=[.19,.135,.078,.078,.078,.078,.18,.183]
    if data[0][0]=="核心":props=[.155,.34,.165,.17,.17]
    assert len(props)==nc and abs(sum(props)-1)<.001
    body=10.25 if nc>=5 else 10.6
    rh=(19.85 if nc>=5 else 22.2)*spacing
    y-=3
    for j,row in enumerate(data):
        x=X
        if j%2==0: fill(c,x,y-rh,TW,rh,E1 if not j else E2)
        if j==0:rule(c,x,y,x+TW,y,ACCENT,.95)
        for i,s in enumerate(row):
            ww=props[i]*TW
            flag=nc==13 and i==7
            f="Bold" if j==0 or flag else ("Sans" if i in (0,5) else "Serif")
            ft=body-.3 if j==0 else body
            tokens=units(s,ft,f,ACCENT if flag or j==0 else INK)
            compose(c,x,y-rh/2-.35*ft,tokens,ww,False,"center")
            x+=ww
        y-=rh
        if j==0:rule(c,X,y,X+TW,y,LINE,.6)

    rule(c,X,y,X+TW,y,ACCENT,.8)
    return y-11*spacing

def furniture(c,num):
    c.bookmarkPage("p"+str(num))
    h=re.search(r"^### +(.+)",PAGES[num-1],re.M)
    c.addOutlineEntry(h.group(1) if h else TITLE,"p"+str(num))
    text(c,X,H-36,"集合与图论　 /　 研究札记","Sans",8.7,ACCENT)
    text(c,W-X,H-36,TITLE if num!=1 else "2026 年 12 月 26 日","Sans",8.7,SOFT,"right")
    rule(c,X,H-45,W-X,H-45,LINE,.6)
    rule(c,X,45,W-X,45,LINE,.6)
    foot="HEXAGONAL SYSTEMS"
    text(c,X,29,"FORCING INDEPENDENCE     /     "+foot,"Sans",7.7,SOFT)
    text(c,W-X,28.5,f"{num}    /    {len(PAGES)}","Sans",8.6,DEEP,"right")

def page(c,n,body,sz=11.5,sp=1):
    if c:furniture(c,n)
    y=H-64
    for raw in body.strip().split("\n\n"):
        s=raw.strip()
        if not s:continue
        if s.startswith("# "):
            y-=5
            text(c,X,y-25,s[2:],"Bold",25.2,DEEP)
            y-=39*sp
        elif s.startswith("## "):
            text(c,X,y-13.2,s[3:],"Sans",13.5,ACCENT)
            y-=32*sp
        elif s.startswith("### "):
            if n==1:y-=6*sp
            t=s[4:]
            no,subtitle=t.split("　",1)
            text(c,X,y-16,no.zfill(2),"Bold",16,ACCENT)
            text(c,X+32,y-16,subtitle,"Bold",16.3,DEEP)
            y-=33*sp
        elif s.startswith("#### "):
            y-=4*sp
            text(c,X,y-12,s[5:],"Bold",12.1,ACCENT)
            y-=23*sp
        elif s.startswith("$$"):
            expr=' '.join(s[2:-2].strip().splitlines())
            fs=14.5
            fw=math(None,0,0,expr,fs,ACCENT)
            if fw>TW-15:raise ValueError((expr,fw))
            math(c,(W-fw)/2,y-14.7*sp,expr,fs,DEEP)
            y-=32*sp if r"\sum" not in expr else 40*sp
        elif s.startswith("|"):
            y=table(c,s,y,sz,sp)
        elif s.startswith("!["):
            cap=s.split("](")[0][2:]
            from hexdraw import draw_hex
            name=s.split("](")[1].split(")")[0].split("/")[-1]
            y=draw_hex(c,X,y-1,TW,cap,name,col,text)
        elif re.match(r"^\[\d+\]",s):
            y=para(c,s,y,9.6,13.2*sp,6*sp,True)
        elif s.startswith("**关键词"):
            y=para(c,s,y,10.1,16*sp,7*sp,False,"Sans",SOFT)
        elif s.startswith("**摘要"):
            y=para(c,s,y,sz-.5,sz*1.62*sp,6*sp,False,"Serif",INK)
        else:
            y=para(c,s,y,sz,sz*1.72*sp,7*sp)
    return y

def build():
    os.environ.setdefault("SOURCE_DATE_EPOCH", "1798272000")  # 2026-12-26 UTC
    c=Canvas(str(PDF),pagesize=A4,pageCompression=1)
    c.setCreator("ReportLab");c.setAuthor("集合与图论研究札记")
    c.setTitle(TITLE)
    c.setSubject("最小规模通项、拼接构造及最优形状分类" if SRC=="论文" else "有完美匹配的六角系统中最大独立集的强迫数与最小反例")
    for n,p in enumerate(PAGES,1):
        size=11.7
        for _ in range(15):
            if page(None,n,p,size,.96)>60:break
            size-=.15
        y0=page(None,n,p,size,1)
        target=74 if n!=len(PAGES) else 62
        sp=min(1.14,max(.955,1+(y0-target)/(H-64-y0-126*(n==1))))
        y=page(c,n,p,size,sp)
        print(f"page {n} body={size:.2f}, spacing={sp:.3f}, remaining={y:.1f}")
        if y<49:raise RuntimeError("page overfull")
        c.showPage()
    c.save()
    print(PDF)

if __name__=="__main__":build()
