"""Vector renderings of the exact cell and vertex data, both PDF and SVG."""
from pathlib import Path
from collections import Counter
from math import sqrt, hypot
import sys
import html

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/"previous"))
from family import construction, expected_arcs
from hexagons import graph, boundary, require

class Pen:
    def __init__(self,c,x,y,width,height,colour,text):
        self.c,self.x,self.y,self.width,self.height,self.colour,self.text=c,x,y,width,height,colour,text
        self.svg=[f'<svg xmlns="http://www.w3.org/2000/svg" width="1300" height="{round(1300*height/width)}" viewBox="0 0 {width} {height}">',
                  f'<rect width="{width}" height="{height}" fill="white"/>']
        if c:c.saveState();c.setLineJoin(1);c.setLineCap(1)
    def line(self,a,b,colour,wd=1):
        x,y=a;u,v=b
        if self.c:
            self.c.setStrokeColor(self.colour(colour));self.c.setLineWidth(wd)
            self.c.line(self.x+x,self.y-y,self.x+u,self.y-v)
        self.svg.append(f'<line x1="{x}" y1="{y}" x2="{u}" y2="{v}" stroke="{colour}" stroke-width="{wd}" stroke-linecap="round"/>')
    def disk(self,pt,r,bg,edge,wd):
        x,y=pt
        if self.c:
            self.c.setStrokeColor(self.colour(edge));self.c.setFillColor(self.colour(bg))
            self.c.setLineWidth(wd);self.c.circle(self.x+x,self.y-y,r,stroke=1,fill=1)
        self.svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{bg}" stroke="{edge}" stroke-width="{wd}"/>')
    def area(self,pts,cl):
        if self.c:
            self.c.setFillColor(self.colour(cl))
            path=self.c.beginPath()
            for i,(x,y) in enumerate(pts):
                (path.lineTo if i else path.moveTo)(self.x+x,self.y-y)
            path.close()
            self.c.drawPath(path,fill=1,stroke=0)
        self.svg.append('<polygon points="'+' '.join(f'{x},{y}' for x,y in pts)+f'" fill="{cl}" stroke="none"/>')
    def label(self,pt,s,sz,clr,fnt="Bold"):
        x,y=pt
        self.text(self.c,self.x+x,self.y-y,s,fnt,sz,clr,"center")
        self.svg.append(f'<text x="{x}" y="{y}" text-anchor="middle" font-size="{sz}" fill="{clr}" font-family="Noto Sans SC, Microsoft YaHei, sans-serif" font-weight="{"bold" if fnt=="Bold" else "normal"}">{html.escape(s)}</text>')
    def arrow(self,a,b,r,clr):
        x,y=a;u,v=b
        L=hypot(x-u,y-v)
        tx,ty=(u-x)/L,(v-y)/L
        x+=tx*r;y+=ty*r
        u-=tx*(r+1);v-=ty*(r+1)
        self.line((x,y),(u-tx*3,v-ty*3),clr,1.05)
        self.area([(u,v),(u-tx*5+ty*2.35,v-ty*5-tx*2.35),(u-tx*5-ty*2.35,v-ty*5+tx*2.35)],clr)
    def end(self,name):
        if self.c:
            self.c.restoreState()
            (BASE/"figures"/name).write_text('\n'.join(self.svg+["</svg>"]),encoding="utf8")


def draw_hex(c,X,y,w,title,name,colour,text):
    if name not in ('hourglass.svg','module22.svg'):return plate(c,X,y,w,title,name,colour,text)
    k=2 if name=="hourglass.svg" else 3
    shape,parts,caps=construction(k)
    g=graph(shape)
    own={v:b for b,S in parts.items() for v in S}
    require(len(own)==len(g)==sum(map(len,parts.values())),"ownership")
    arcs={(own[x],own[y]) for x in g if x[1]%3==1 for y in g[x] if own[x]!=own[y]}
    require(expected_arcs(k)<=arcs,"diagram order")
    TEAL="#00695F"; DEEP="#123947"; BROWN="#914315"; INK="#182E36"
    WHITE="#FFFFFF";GREY="#8B9EA1";ACCENT="#225685";SOFT="#53676F"
    LEFT="#E5F4EF"; MIDDLE="#E4EFF8"
    desc={'A0':'A','A1':'B','Z0':'Z','Y0':'Y0','Y1':'Y1','X0':'X','G0':'G','G1':'H'}
    if k==2:
        H=239
        scale=13.25
        x0=w*.242
    else:
        H=192
        scale=10.75
        x0=w*.5-3*sqrt(3)*scale
    pen=Pen(c,X,y,w,H,colour,text)
    def pt(x,t):return (x0+sqrt(3)*x*scale,H/2-t*scale)
    def lab(p):
        return desc[p] if k==2 else ("V" if p=="C" else p)
    def hue(p):
        return TEAL if p in caps else ACCENT if p=="C" else BROWN
    for b,crd in sorted(caps.items()):
        for cell in sorted(crd):
            pen.area([pt(*xy) for xy in boundary(cell)],LEFT)
    if k>2:
        for i in (1,2):
            pen.area([pt(*xy) for xy in boundary((i,0))],MIDDLE)
    for v in sorted(g):
        for u in sorted(g[v]):
            if u<=v:continue
            match=own[u]==own[v]
            color=hue(own[u]) if match else GREY
            thick=(2.85 if len(parts[own[u]])==2 else 1.36) if match else 1.01
            pen.line(pt(*u),pt(*v),color,thick)
    for x,t in sorted(g):
        pen.disk(pt(x,t),2.57 if k==2 else 2.1,INK if t%3==1 else WHITE,INK,1 if k==2 else .86)
    for b,crd in sorted(caps.items()):
        if b[0] in "TB":
            q,r=min(crd)
        else:
            q,r=max(crd,key=lambda qr:abs(qr[1]))
        x,t=pt(2*q+r,3*r)
        pen.label((x,t+(4.2 if k==2 else 3.4)),lab(b),11.8 if k==2 else 9.5,hue(b))
    for b,vs in sorted(parts.items()):
        if len(vs)!=2:continue
        (u,t),(v,r)=sorted(vs)
        x,t=pt(u,(t+r)/2)
        d=1 if b[-1]=="1" else -1
        if k==2:
            off=10.9 if b[0] in "ZX" else 14.0*d
            pen.label((x+off,t+3.8),lab(b),10.6,BROWN)
        else:
            off=10 if b[0] in "ZX" else 11.6*d
            if b[0] in "ZX":off*=(-d)
            pen.label((x+off,t+3.15),lab(b),8.55,BROWN)
    if k==3:
        pen.label((pt(2,0)[0],H/2+3.8),"V",11,ACCENT)
    if k==2:
        pen.line((w*.493,10),(w*.493,H-10),"#B7C9C9",.65)
        levels=[["A0","A1"],["Z0"],["Y0","Y1"],["X0"],["G0","G1"]]
        pos={b:(w*.748 + (i-(len(row)-1)/2)*102,26+j*(H-52)/4) for j,row in enumerate(levels) for i,b in enumerate(row)}
        R=12.3
        for src,dst in sorted(expected_arcs(2)):
            pen.arrow(pos[src],pos[dst],R,SOFT)
        for b,(x,t) in pos.items():
            col=hue(b)
            pen.disk((x,t),R,LEFT if b in caps else "#FBF0E8",col,1.25)
            pen.label((x,t+3.8),lab(b),10.7,col)
    pen.end(name)
    out=y-H
    text(c,X+w/2,out-10,title,"Sans",9.1,SOFT,"center")
    return out-25




import json, gzip
sys.path.insert(0,str(BASE/"code"))
from chain import chain, tiles
from lattice import dec, walk, Poset, near
TEAL="#007264"
GREEN="#B1E0D5"
SKY="#D9EBF8"
DARK="#103746"
ORANGE="#EB9860"
GREY="#4D6A73"
PALE="#F3F6F6"

def paint(p,S,box,fill,links=(),labels=(),wd=.77):
    points={v for p0 in S for v in walk(p0)}
    lo=min(u for u,v in points);hi=max(u for u,v in points)
    a=min(v for u,v in points);b=max(v for u,v in points)
    x,y,w,h=box
    mag=min(w/(sqrt(3)*(hi-lo)),h/(b-a))
    def pt(v):
        u,t=v
        return (x+w*.5+mag*sqrt(3)*(u-.5*(lo+hi)),y+h*.5+mag*(.5*(a+b)-t))
    edges={}
    for c in sorted(S):
        verts=walk(c)
        p.area([pt(v) for v in verts],fill.get(c,PALE))
        for v,u in zip(verts,verts[1:]+verts[:1]):
            t=tuple(sorted((v,u)))
            edges[t]=edges.get(t,0)+1
    for (v,u),n in sorted(edges.items()):
        p.line(pt(v),pt(u),DARK if n==1 else GREY,wd*(1.25 if n==1 else .85))
    for j,k in links:
        s,t=sorted(set(walk(j))&set(walk(k)))
        p.line(pt(s),pt(t),"#952E10",wd*3.6)
        for v in (s,t):p.disk(pt(v),1.8,"#952E10","#952E10",.6)
    for c,txt,col in labels:
        q,r=c
        tx,ty=pt((2*q+r,3*r))
        size=min(mag*1.28,10)
        p.label((tx,ty+.34*size),txt,size,col)
    return pt

def plate(c,X,y,w,title,name,colour,text):
    H={'chain57.svg':151,'tileports.svg':129,'nine14.svg':343,'eight31.svg':222,'tree57.svg':103,'ring.svg':152,
       'contact.svg':133,'branches.svg':184,'wheel.svg':157,'exceptions.svg':162}[name]
    pen=Pen(c,X,y,w,H,colour,text)
    if name=="tree57.svg":
        P=Poset(chain(7))
        own=[{i for i in P.terminals if P.touch[i]&C}
             for C in sorted(P.other,key=lambda s:min(q for q,r in s))]
        assert list(map(len,own))==[6,4,6]
        cap=set(own[0]&own[1])|set(own[1]&own[2])
        assert len(cap)==2
        pos=[(w*i/6,46) for i in (1,3,5)]
        M={}
        for j in (0,2):
            x,z=pos[j]; sign=1 if j==2 else -1
            for a,t in enumerate(sorted(own[j]-cap)):
                dx,dy=[(-25,-32),(25,-32),(56,0),(25,32),(-25,32)][a]
                M[t]=(x+sign*dx,z+dy)
        for j,t in enumerate(sorted(own[1]-cap)): M[t]=(pos[1][0],14+64*j)
        for j in (0,2):
            t,=own[j]&cap
            M[t]=((pos[j][0]+pos[1][0])/2,46)
        for j,u in enumerate(own):
            for t in sorted(u): pen.line(pos[j],M[t],GREY,1.2)
        for j,(u,v) in enumerate(pos):
            pen.area([(u-13,v-12),(u+13,v-12),(u+13,v+12),(u-13,v+12)],DARK)
            pen.label((u,v+3.4),('R','F','R')[j],10,'#FFFFFF')
        for t,xy in sorted(M.items()):
            pen.disk(xy,6,TEAL if t in cap else '#E5F3EF',TEAL,1.4)
    elif name=="chain57.svg":
        units=tiles(7)
        S=chain(7)
        joins=[(s,t) for (_,A),(_,B) in zip(units,units[1:]) for s in A for t in near(s)&B]
        assert len(joins)==2
        fill={c:("#F6D3B0" if p==2 else "#B1E0D5") for p,U in units for c in U}
        pt=paint(pen,S,(3,4,w-6,H-31),fill,joins,wd=.92)
        for k,U in units:
            mid=sum(pt((2*q+r,3*r))[0] for q,r in U)/len(U)
            pen.label((mid,H-8),f"{len(U)} 面",10.1,"#97421C" if k==2 else TEAL)
    elif name=="tileports.svg":
        for j,rec in enumerate(json.loads((BASE/'data'/'ports6.json').read_text("utf8"))):
            S=dec(rec["shape"])
            elig=set().union(*(set(i) for i in rec["eligible"]))
            colours={d:(TEAL if P["index"] in elig else "#DAE0E4")
                     for P in rec["ports"] for d in dec(P["cap"])}
            paint(pen,S,(j*w/5+4,3,w/5-8,H-27),colours,wd=.65)
            pen.label(((j+.5)*w/5,H-8),f"类型 {j+1}",9.5,DARK)
    elif name=="nine14.svg":
        for rec in json.loads((BASE/'data'/'nine14.json').read_text("utf8")):
            i=rec["id"];row,col=divmod(i-1,3)
            x=col*w/3;y0=row*H/3
            P=Poset(dec(rec["cells"]))
            fill={v:GREEN for t in P.terminals for v in P.inter[t]}
            fill.update({tuple(v):ORANGE for v in rec["removable"]})
            paint(pen,P.S,(x+6,y0+4,w/3-12,H/3-27),fill,wd=.75)
            pen.label((x+w/6,y0+H/3-7),f"{i:02}    /    {rec['vertices']} 点",9.5,
                      "#97421C" if rec["removable"] else DARK)
    elif name=='eight31.svg':
        with gzip.open(BASE/'data'/'optimal'/'k4_8.txt.gz','rt') as f:
            for j,row in enumerate(f):
                P=Poset(dec(row))
                fill={v:(GREEN if t in P.sources else "#F7C396") for t in P.terminals for v in P.inter[t]}
                r,u=divmod(j,4); x=u*w/4;y0=r*H/2
                paint(pen,P.S,(x+8,y0+4,w/4-16,H/2-28),fill,wd=.66)
                pen.label((x+w/8,y0+H/2-7),f"{j+1:02}    /    {len(P.g)} 点",8.85,DARK)
    elif name=='ring.svg':
        P=Poset(chain(3))
        B={p for p,r in P.faces.items() if len(r)==0}
        A=P.other[0]-B
        U=set().union(*(near(x) for x in B))-B
        T=P.S-P.other[0]
        assert A<=U and len(T)==12 and len(B)==4
        h=(w-11)/2
        paint(pen,P.S,(3,3,h-6,H-26),{**{v:GREEN for v in B},**{v:"#F7C396" for v in A}})
        paint(pen,P.S|U,(h+12,3,h-6,H-26),{**{v:GREEN for v in B},**{v:SKY for v in U},
                                           **{v:"#F7C396" for v in T}})
        pen.label((h/2,H-6),"B    /    4 格核心",9.5,DARK)
        pen.label((h*1.5+11,H-6),"P    /    外扩一层",9.5,DARK)
    elif name=='contact.svg':
        base={'o':(0,0),'a':(1,0),'b':(0,1),'r':(-1,0),'s':(0,-1),'g':(1,-1),
              'v':(2,-1),'p':(2,0),'x':(1,-2),'y':(2,-2),'z':(3,-2),'e':(3,-1)}
        diamond={**base,'c':(1,1),'d':(0,2),"e'":(-1,3),"y'":(-2,2),"z'":(-2,3)}
        for j,A in enumerate([base,diamond]):
            fill={A[k]:GREEN for k in ("abcd" if j else "ab")}
            fill.update({A[k]:"#F6C492" for k in ("op" if j else "o")})
            fill.update({A[k]:SKY for k in ('x','y')})
            if j:
                fill[A["e'"]]="#D4E9E1"
                fill[A["z'"]]=SKY
            paint(pen,set(A.values()),(w*.5*j+9,4,w*.5-18,H-13),fill,
                labels=[(v,b,DARK) for b,v in A.items()],wd=.67)
    elif name=='branches.svg':
        for j,rec in enumerate(json.loads((BASE/'data'/'branches.json').read_text('utf8'))):
            S=dec(rec['cells'])
            P=Poset(S)
            fill={p:(TEAL if len(P.inter[t])==6 else GREEN if len(P.inter[t])==4 else '#E5EEF0')
                for t in P.terminals for p in P.inter[t]}
            assert list(fill.values()).count(TEAL)==6
            for t in P.terminals:
                if len(P.inter[t])==6:
                    for p in P.touch[t]:
                        fill[p]='#FCC891'
            for t in range(3):
                box=(w*.5*j+6,4,w*.5-12,H-26)
                verts={v for p in S for v in walk(p)}
                scale=min(box[2]/(sqrt(3)*(max(x for x,y in verts)-min(x for x,y in verts))),
                          box[3]/(max(y for x,y in verts)-min(y for x,y in verts)))
                if not t or scale>best[0]:best=(scale,S,fill)
                S={(-r,q+r) for q,r in S}
                fill={(-r,q+r):v for (q,r),v in fill.items()}
            paint(pen,best[1],box,best[2],wd=.58)
            pen.label((w*(.25+j*.5),H-6),f"k = {rec['k']}    /    {rec['h']} 面",9.2,DARK)
    elif name=='wheel.svg':
        from outer import W,X as armtop,L,R,tile,g,centre
        for j,S in enumerate([tile(0),tile(0)|tile(1)]):
            assert len(S)==49+36*j
            fill={p:SKY for i in range(j+1) for p in g(i,armtop)}
            fill.update({p:'#F7DCBA' for i in range(j+1) for p in g(i,L|R)})
            fill.update({p:GREEN for i in range(j+1) for p in g(i,W)})
            fill.update({centre(i):ORANGE for i in range(j+1)})
            paint(pen,S,((.47 if j else 0)*w+3,4,(.53 if j else .47)*w-6,H-27),fill,
                labels=[(centre(i),'W',DARK) for i in range(j+1)],wd=.64)
            pen.label((w*(.735 if j else .235),H-7),('49 格','49 + 49 - 13 = 85 格')[j],9.3,DARK)
    elif name=='exceptions.svg':
        from outer import W,R,g,centre,build
        for j,k in enumerate([10,12]):
            S=build(k,2)
            P=Poset(S)
            assert len(P.terminals)==2*k and len(S)==(86 if not j else 103)
            fill={p:SKY for t in P.terminals for p in P.inter[t]}
            fill.update({p:'#F7DCBA' for p in R})
            fill.update({p:GREEN for i in range(2) for p in g(i,W)})
            fill.update({centre(i):ORANGE for i in range(2)})
            paint(pen,S,(w*.5*j+4,4,w*.5-8,H-27),fill,wd=.57)
            pen.label((w*(.25+j*.5),H-7),f"k = {k}    /    {len(S)} 面",9.1,DARK)
    pen.end(name)
    text(c,X+w/2,y-H-10,title,"Sans",9.1,"#53676F","center")
    return y-H-25
