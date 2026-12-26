"""Rebuild the paper's vector drawings from the midpoint recurrence."""
from math import pi, sin, cos
from pathlib import Path
out=Path(__file__).resolve().parent/'figures'
out.mkdir(exist_ok=True)
colors=['#a3c5ff','#4879ed','#1d46c4','#709efa','#c9deff','#355fe2','#85b2ff','#254dbf','#527cf0']
jade=['#99d9c6','#32ae9c','#147366','#6fc8b6','#c6ebdd','#1b9182','#77cdb9','#236a66','#36aa99']
def make(name,n,m,palette=colors,mode='',axis=False):
    a=pi/n
    p=[complex(-sin((2*i+1)*a),-cos((2*i+1)*a))/cos(a) for i in range(n)]
    L=-p[0]/(2*n-1)
    top=max(z.imag for z in p)
    span=max(2*max(z.real for z in p),top+1)
    s=480/span
    for i in range(m):p.append((p[i]+p[i+1])/2)
    ink='#193775' if palette==colors else '#164b47'
    def xy(z):return (250+s*z.real,250-s*(z.imag-(top-1)/2))
    def co(z):return '%.6f,%.6f'%xy(z)
    doc=['<svg xmlns="http://www.w3.org/2000/svg" width="500" height="500" viewBox="0 0 500 500" fill="none" stroke-linejoin="round" stroke-linecap="round">']
    def path(points,col=ink,width=2,fill='none',close=False,other=''):
        doc.append(f'<path stroke="{col}" stroke-width="{width}" fill="{fill}" d="M'+ ' L'.join(co(t) for t in points)+(' Z' if close else '')+f'" {other}/>')
    def marker(z,r,color='#ff532a',edge='white',w=3):
        x,y=xy(z);doc.append(f'<circle cx="{x}" cy="{y}" r="{r}" stroke="{edge}" stroke-width="{w}" fill="{color}"/>')
    if mode=='construction':
        path([p[m-1],p[m+n-2],p[m+n-1]],'none',0,'#e1ebff',True)
    elif mode=='ray':
        path(p[:n],'none',0,'#e7f0ff',True)
    elif mode=='triangle':
        path(p[:3],'none',0,'#eff3fc',True)
    else:
        for i in range(m):
            c=palette[i%len(palette)]
            path([p[i],p[n+i-1],p[n+i]],c,.8,c,True)
    path(p[:n],ink,3.5 if mode else 2.5,'none',True)
    for i in range(m):
        path(p[n+i-1:n+i+1],ink,3.6 if mode else 1.65)
    if mode=='construction':
        path([p[m-1],p[m]],'#ed552a',7)
        path(p[-2:],'#144bef',7)
        for t in [p[m-1],p[m]]:marker(t,8,'#ed552a',w=2)
        marker(p[-2],8,ink);marker(p[-1],10,'#144bef',w=2)
    elif mode=='ray':
        path([p[0],-p[0]],'#6082cc',3,other='stroke-dasharray="7,9"')
        marker(p[0],9,ink);marker(0,6,'white',ink,3);marker(L,9)
    elif mode=='triangle':
        path([p[0],p[4]],'#e75529',2.7,other='stroke-dasharray="5,6"')
        for i in [0,4,8]:marker(p[i],6.5,'#e95729',w=2)
        marker(L,4.5,ink,'white',1.8)
    else:
        if axis:
            for c,w in [('white',6),('#0b1934',3)]:
                for v in (1,1j):path([v*8/s,-v*8/s],c,w)
        marker(L,8 if n==4 else 9)
    (out/(name+'.svg')).write_text(''.join(doc)+'</svg>')
make('square',4,23,axis=True)
for i in (1,2,3,4,5):make('step'+str(i),4,i,mode='construction')
for n in (3,4,5,6,8):make('ray'+str(n),n,0,mode='ray')
for n,m in [(3,8),(5,42),(6,72),(8,186),(12,480)]:make('walk'+str(n),n,m)
make('triangle',3,8,mode='triangle')
make('hex',6,92,jade)
make('pentagon',5,46,jade)
make('octagon',8,190,jade)

for n in (4,5,6,8):make('same'+str(n),n,24,jade)
