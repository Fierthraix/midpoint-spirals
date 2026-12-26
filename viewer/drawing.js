'use strict';
const palettes = [
 ['Cobalt','#172f79','#a3c5ff','#4879ed','#1d46c4','#709efa','#c9deff','#355fe2','#85b2ff','#254dbf','#527cf0'],
 ['Jade','#103d3a','#99d9c6','#32ae9c','#147366','#6fc8b6','#c6ebdd','#1b9182','#77cdb9','#236a66','#36aa99'],
 ['Ember','#772a18','#ffc578','#f78949','#cf422c','#f89960','#ffddb1','#ed5b32','#ffb577','#c84336','#fb8651'],
 ['Graphite','#232d3b','#c1cbd7','#7a8b9c','#48566a','#a4adbf','#dbe1e8','#68798c','#9daebe','#59697c','#8192a2'],
 ['No fill','#172033']
];
const prettyName=n=>['','','','Triangle','Square','Pentagon','Hexagon','Heptagon','Octagon','Nonagon','Decagon','Hendecagon','Dodecagon'][n] || n+'-gon';
function polygon(n){
  const a=Math.PI/n, radius=1/Math.cos(a), w=2*n-1;
  const X=[],Y=[];
  for(let i=0;i<n;i++){
    X.push(-radius*Math.sin((2*i+1)*a));Y.push(-radius*Math.cos((2*i+1)*a));
  }
  if(n===4){X.splice(0,4,-1,-1,1,1);Y.splice(0,4,-1,1,1,-1)}
  const left=Math.min(...X),right=Math.max(...X),top=Math.max(...Y);
  return {n,X,Y, lx:-X[0]/w,ly:1/w, h:top+1,w:right-left, cy:(top-1)/2,
    ensure(m){
      while(X.length<n+m){
        const i=X.length-n;
        X.push((X[i]+X[i+1])/2);Y.push((Y[i]+Y[i+1])/2);
      }
    }};
}
// Canvas and SVG share this rendering pass. Each colored triangle has the
// new segment as one of its edges. The original closing edge is never queued.
function render(g,m,opt,width,height,ctx,zoom=1,cx=0,cy=g.cy) {
  const {n,X,Y,lx,ly}=g;g.ensure(m);
  const save=!ctx, pen=palettes[opt.palette],stroke=pen[1];
  const unit=save ? 1.7:1;
  const pad=save?64:width<650?42:100, vpad=save?64:height<530?120:158;
  const s=zoom*Math.min((width-pad)/g.w,(height-vpad)/g.h);
  const x=v=>(v-cx)*s+width/2, y=v=>height/2-(v-cy)*s-(save?0:9);
  const fmt=t=>+t.toFixed(7);
  const file=save?['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 '+width+' '+height+'" width="'+width+'" height="'+height+'" stroke-linejoin="round" stroke-linecap="round"><title>'+prettyName(n)+' · '+m+' iterations</title>']:null;
  function path(i,j,k,color,sw){
    let a=x(X[i]),b=y(Y[i]),c=x(X[j]),d=y(Y[j]),e=k<0?c:x(X[k]),f=k<0?d:y(Y[k]);
    if(save){
      file.push('<path d="M'+fmt(a)+' '+fmt(b)+'L'+fmt(c)+' '+fmt(d)+(k<0?'':'L'+fmt(e)+' '+fmt(f)+'Z')+'" fill="'+(k<0?'none':color)+'" stroke="'+color+'" stroke-width="'+fmt(sw*unit)+'"/>');return
    }
    if(Math.max(a,c,e)<-6||Math.max(b,d,f)<-6||Math.min(a,c,e)>width+6||Math.min(b,d,f)>height+6)return;
    ctx.beginPath();ctx.moveTo(a,b);ctx.lineTo(c,d);
    if(k>=0){ctx.lineTo(e,f);ctx.closePath();ctx.fillStyle=color;ctx.fill()}
    ctx.lineWidth=sw*unit;ctx.strokeStyle=color;ctx.stroke()
  }
  function marker(u,v,r,fill,line){
    let a=x(u),b=y(v);
    if(save){file.push('<circle cx="'+fmt(a)+'" cy="'+fmt(b)+'" r="'+r*unit+'" fill="'+fill+'" stroke="'+line+'" stroke-width="'+unit*2+'"/>');return}
    if(a<-10||a>width+10||b<-10||b>height+10)return;
    ctx.beginPath();ctx.arc(a,b,r,0,Math.PI*2);ctx.fillStyle=fill;ctx.fill();ctx.strokeStyle=line;ctx.lineWidth=2;ctx.stroke()
  }
  if(ctx){ctx.clearRect(0,0,width,height);ctx.lineJoin='round';ctx.lineCap='round'}
  // Once a whole moving window is below a fraction of a pixel, its convex
  // combinations are invisible too. Keep full precision for the next zoom.
  let end=m;
  if(m>n && (!save || m>5000)){
    const eps=(save?1e-7:.08)/s;
    for(let i=n,run=0;i<n+m;i++){
      if(Math.abs(X[i]-lx)<eps&&Math.abs(Y[i]-ly)<eps)run++;else run=0;
      if(run>=n){end=i-n+1;break}
    }
  }
  if(pen.length>2)for(let i=0;i<end;i++)path(i,i+n-1,i+n,pen[2+i%(pen.length-2)],.75);
  for(let i=0;i<n;i++)path(i,(i+1)%n,-1,stroke,1.85);
  for(let i=0;i<end;i++)path(i+n-1,i+n,-1,stroke,1.25);
  if(opt.dots)for(let i=n;i<n+end;i++)marker(X[i],Y[i],3.45,'white',stroke);
  if(opt.guide&&m){
    let i=m-1,j=i+n;
    path(i,i+1,-1,'#fff',5);path(i,i+1,-1,'#ef522b',2.8);
    path(j-1,j,-1,'#fff',5);path(j-1,j,-1,'#182335',2.8);
    for(const a of [i,i+1,j])marker(X[a],Y[a],4.15,a===j?'#182335':'#ef522b','white')
  }
  if(opt.origin){
    const u=x(0),v=y(0),r=5.3*unit;
    for(const [color,sw] of [['#fff',4],['#182335',1.9]]){
      if(save)file.push('<path d="M'+(u-r)+' '+v+'h'+2*r+'M'+u+' '+(v-r)+'v'+2*r+'" stroke="'+color+'" stroke-width="'+unit*sw+'"/>');
      else{ctx.beginPath();ctx.moveTo(u-r,v);ctx.lineTo(u+r,v);ctx.moveTo(u,v-r);ctx.lineTo(u,v+r);ctx.lineWidth=sw;ctx.strokeStyle=color;ctx.stroke()}
    }
  }
  if(opt.point)marker(lx,ly,5.6,'#fc5026','white');
  if(save){file.push('</svg>');return new Blob(file,{type:'image/svg+xml'})}
  return s
}
