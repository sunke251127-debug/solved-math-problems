"""Draw the seven windows and every completion of a fixed contact set."""
import argparse
from math import sqrt

from room_windows import DATA, PAIRS, MARKS, SPOTS, closed, pin_choices

INK = '#133246'
DARK = '#184f68'
AQUA = '#087d83'
GOLD = '#ed9933'
GRID = '#96b4bd'
PALE = '#f2f7f8'


def picture():
    a = ['<svg xmlns="http://www.w3.org/2000/svg" width="1176" height="1490" '
         'viewBox="0 0 1176 1490" role="img" aria-labelledby="name desc">',
         '<title id="name">七种端块及其接触格</title>',
         '<desc id="desc">蓝绿色表示端块，橙色带圆心表示区域接触格。左列灰边空格必须为空。右列每一行都保持橙色格的坐标不动，画出全部可能端块。</desc>',
         '<rect width="1176" height="1490" fill="white"/>']

    def text(x,y,message,size=20,colour=INK,weight=400,align='start'):
        a.append(f'<text font-family="Segoe UI, Noto Sans CJK SC, Microsoft YaHei, sans-serif" '
                 f'font-size="{size}" fill="{colour}" font-weight="{weight}" '
                 f'text-anchor="{align}" x="{x}" y="{y}">{message}</text>')

    def polygon(x,y,r,colour,border,stroke,pin=False):
        off = [(0,-2),(1,-1),(1,1),(0,2),(-1,1),(-1,-1),(0,-2)]
        xy = ' '.join(f'{x+i*sqrt(3)*r/2:.2f},{y+j*r/2:.2f}' for i,j in off)
        a.append(f'<polygon points="{xy}" fill="{colour}" stroke="{border}" '
                 f'stroke-width="{stroke}" stroke-linejoin="round"/>')
        if pin:
            a.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r*.25:.2f}" fill="{INK}"/>')

    def drawing(x,y,w,h,X,P,allpts,outline=False):
        pts = {p:(sqrt(3)*(p[0]+p[1]/2), -1.5*p[1]) for p in allpts}
        xs,ys = zip(*pts.values())
        r = min(w/(max(xs)-min(xs)+sqrt(3)), h/(max(ys)-min(ys)+2))
        l = x-(min(xs)+max(xs))*r/2
        t = y-(min(ys)+max(ys))*r/2
        for p,(u,v) in sorted(pts.items(),key=lambda r:(r[0] in X or r[0] in P,r[0])):
            if p in P:
                polygon(l+u*r,t+v*r,r,GOLD,'white',1.65,True)
            elif p in X:
                polygon(l+u*r,t+v*r,r,AQUA,'white',1.65)
            elif outline:
                polygon(l+u*r,t+v*r,r,'white',GRID,1.2)

    text(38,58,'七种端块与接触格重构',36,INK,700)
    text(1135,55,'H(k)     /     k ≥ 2',21,DARK,600,'end')
    for x,col,stroke,label in [(51,AQUA,AQUA,'端块 X'),(226,GOLD,GOLD,'接触格 P'),(422,'white',GRID,'必须留空')]:
        polygon(x,107,14,col,stroke,1.8,col==GOLD)
        text(x+25,114,label,20,INK)
    text(664,114,'同一行的右图保持所有橙色格的坐标不动。',20,DARK)
    a.append(f'<rect x="22" y="150" width="1132" height="51" rx="5" fill="{INK}"/>')
    for x,label in [(45,'编号 m'),(257,'完整邻域'),(466,'接触格二阶矩'),(837,'固定接触格后，端块的全部摆法')]:
        text(x,183,label,18,'white',600,'start' if x==45 else 'middle')

    for row,j in enumerate([0,2,3,1,5,6,4]):
        X,P = map(frozenset,PAIRS[j])
        y = 286+172*row
        if row%2:
            a.append(f'<rect x="22" y="{y-85}" width="1132" height="170" fill="{PALE}"/>')
        text(75,y+9,MARKS[j],30,DARK,700,'middle')
        drawing(256,y,201,145,X,P,closed(X),True)
        text(465,y+9,SPOTS[j],27,INK,600,'middle')
        W = [frozenset(v) for v in sorted(sorted(u) for u in pin_choices(P))]
        assert X in W and len(W)=={1:6,2:2,3:1}[len(P)]
        pts = P.union(*W)
        w = min(189,548/len(W))
        for i,T in enumerate(W):
            drawing(826+(i-(len(W)-1)/2)*w,y,w-8,135,T,P,pts)
        text(1125,y+8,'×'+str(len(W)),20,DARK,600,'middle')
    a.append(f'<path d="M35 1414 H1141" fill="none" stroke="{GRID}" stroke-width="1.5"/>')
    text(38,1456,'编号 m 是端块格心间平方距离的有序对总和。每个右图都可在相应阶数的某个最优图中实现。',19,DARK)
    return '\n'.join(a+['</svg>',''])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    opts = p.parse_args()
    path = DATA/'room_windows.svg'
    doc = picture()
    if opts.write:
        path.write_text(doc,encoding='utf8',newline='\n')
    elif path.read_text(encoding='utf8')!=doc:
        raise ValueError(path)


if __name__=='__main__':
    main()
