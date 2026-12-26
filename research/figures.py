"""Generate the figures with the same sequential rule as the proofs. Standard library only."""
from pathlib import Path
from math import cos, sin, pi
from fractions import Fraction as F
out = Path(__file__).parent/'figures'
out.mkdir(exist_ok=True)
ink='#162c42'
blue='#1156ab'
red='#c84624'
teal='#007d70'
pale='#b2c6d5'
gray='#608198'
def walk(seed, a, steps):
    p=list(seed)
    for k in range(steps):
        p.append(tuple((1-a(k))*u+a(k)*v for u,v in zip(p[k],p[k+1])))
    return p
def svg(w,h):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" stroke-linejoin="round" stroke-linecap="round">']
def save(g,name):
    (out/(name+'.svg')).write_text('\n'.join(g+['</svg>'])+'\n')
def line(g,x,y,c=ink,w=1,dash=''):
    pattern=f'stroke-dasharray="{dash}"' if dash else ''
    g.append(f'<path d="M{x[0]:.4f},{x[1]:.4f} L{y[0]:.4f},{y[1]:.4f}" stroke="{c}" stroke-width="{w}" {pattern}/>')
def dot(g,x,r=3,c=red):
    g.append(f'<circle cx="{x[0]:.4f}" cy="{x[1]:.4f}" r="{r}" fill="{c}" stroke="white" stroke-width="1.25"/>')
def fill(g,pts,col):
    xy=' '.join(f'{x:.4f},{y:.4f}' for x,y in pts)
    g.append(f'<polygon points="{xy}" fill="{col}"/>')
def trace(g,p,n,cols,edge,frame=ink,width=1.1):
    for i in range(len(p)-n):
        fill(g,[p[i],p[i+n-1],p[i+n]],cols[i%len(cols)])
    for j in range(n):
        line(g,p[j],p[(j+1)%n],frame,1.65)
    for j in range(n-1,len(p)-1):
        line(g,p[j],p[j+1],edge,width)
def irregular(p):
    return all((b[0]-a[0])*(c[1]-a[1]) > (c[0]-a[0])*(b[1]-a[1])
               for i,a in enumerate(p) for j,b in enumerate(p) for k,c in enumerate(p) if i<j<k)
def highlight(g,p,i,n,scale=1):
    for j,c in [(i+1,teal),(i+n-1,red),(i+n,red),(i,blue)]:
        line(g,p[j],p[j+1],c,2.75*scale)
    for j,c in [(i,blue),(i+1,teal),(i+n,red)]:
        dot(g,p[j],4.4*scale,c)
def figure1():
    g=svg(620,232)
    seed1=[(150-125*sin((2*j+1)*pi/6),116+125*cos((2*j+1)*pi/6)) for j in range(6)]
    seed2=[(380,216),(332,89),(419,10),(543,34),(607,119),(541,206)]
    for v,af in [(seed1,lambda k:.5),(seed2,lambda k:[.32,.68,.52,.23,.70,.46,.59][k%7])]:
        assert irregular(v)
        p=walk(v,af,64)
        trace(g,p,6,['#eef4fa','#d9e7f3','#f8fafc','#e2ebf6'],gray)
        highlight(g,p,5,6)
    save(g,'contacts')
def criterion():
    g=svg(590,159)
    for u,pts in [(0,[(39,44),(243,44),(262,126),(121,147),(27,97)]),
                  (300,[(39,44),(243,44),(262,126),(121,12),(27,97)])]:
        p=[(u+x,y) for x,y in pts]
        line(g,(u+6,44),(u+286,44),gray,1,'4 4')
        for j in range(1,4):line(g,p[j],p[j+1],ink,1.8)
        line(g,p[0],p[1],blue,3.5)
        m=(u+122,44)
        line(g,p[-1],m,red,1.9)
        for j,v in enumerate(p):dot(g,v,4.2,blue if j<2 else ink)
        dot(g,m,4.2,red)
        if u:
            for v in (p[2],p[4]):
                t=(44-12)/(v[1]-12)
                dot(g,(p[3][0]+(v[0]-p[3][0])*t,44),5.4,red)
    save(g,'test')
def limits():
    g=svg(600,226)
    for u,a in [(43,lambda k:.5),(343,lambda k:2**(-k-4))]:
        seed=[(u,218),(u,8),(u+210,8),(u+210,218)]
        p=walk(seed,a,48)
        trace(g,p,4,['#e8f2fc','#d3e5f5','#e1ebf7','#f2f7fb'],blue,ink,1.2)
        if u==43:dot(g,(u+120,98),4.5)
        else:
            for v in p[-4:]:dot(g,v,3.9)
    save(g,'limits')
def binary():
    n=6
    B=(n-1)**2//2+1
    seed=[tuple(F(int(i==j)) for i in range(n)) for j in range(n)]
    p=walk(seed,lambda k:F(1,2),B)
    g=svg(596,167)
    for x,b in [(72,B-1),(370,B)]:
        M=p[b:b+n]
        o=[min(a,b) for a,b in zip(M[0],M[n//2])]
        assert sum(o)==(0 if b==B-1 else F(1,8))
        for i,row in enumerate(M):
            for j,c in enumerate(row):
                shade='#edf2f6' if not c else '#8aaac9'
                if i in [0,3] and c:shade=red if o[j] else blue
                g.append(f'<rect x="{x+j*26}" y="{7+i*26}" width="23" height="23" rx="2" fill="{shade}"/>')
            if i in (0,3):dot(g,(x-12,18.5+26*i),3.75,ink)
    save(g,'overlap')
def sweep():
    g=svg(600,159)
    for r in range(3):
        for j in range(5-r):
            pt=(49+116*j+58*r,20+59*r)
            if r<2:
                if j<4-r:line(g,pt,(pt[0]+58,pt[1]+59),pale,1.8)
                if j>0:line(g,pt,(pt[0]-58,pt[1]+59),pale,1.8)
    for path in [(0,0,0),(3,2,1),(4,3,2)]:
        for r in range(2):
            line(g,(49+116*path[r]+58*r,20+59*r),(49+116*path[r+1]+58*(r+1),79+59*r),blue,3)
    for r in range(3):
        for j in range(5-r):
            dot(g,(49+116*j+58*r,20+59*r),7.3,blue if j in (0,3-r,4-r) else pale)
    save(g,'transport')
def returning():
    """Two weak four-point seeds, both with the flat side at the top."""
    g=svg(600,144)
    for u,seed in [(0,[(94,18),(266,18),(189,128),(16,18)]),
                   (300,[(18,18),(192,18),(272,18),(104,128)])]:
        p=walk([(u+x,y) for x,y in seed],lambda k:.5,2)
        fill(g,p[:4],'#edf3fa')
        for i in range(4):
            line(g,p[i],p[(i+1)%4],ink,1.8)
        line(g,p[0],p[1],blue,10)
        line(g,p[3],p[4],red,3.3)
        line(g,p[4],p[5],red,3.3)
        for v in p[:4]:dot(g,v,4.7,ink)
        for v in p[4:]:dot(g,v,4.7,red)
    save(g,'return')

def original_square():
    g=svg(630,119)
    for j in range(5):
        x=128*j+6
        p=walk([(x,112),(x,6),(x+106,6),(x+106,112)],lambda k:.5,5)
        fill(g,p[:4],'#f2f6fb')
        for k in range(4):
            line(g,p[k],p[(k+1)%4],ink,1.8)
        palette=[blue,teal,gray,red,red]
        for k in range(j+1):
            line(g,p[k+3],p[k+4],palette[k],3 if k!=2 else 2)
        dot(g,p[j+4],4.7,palette[j])
        if j==4:dot(g,p[7],3.8,red)
    save(g,'square')

if __name__=='__main__':
    figure1()
    original_square()
    criterion()
    returning()
    sweep()
    binary()
    limits()
