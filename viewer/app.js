'use strict';
const $=id=>document.getElementById(id), all=selector=>document.querySelectorAll(selector);
const icons={
 plus:'M5 12h14M12 5v14',minus:'M5 12h14',book:'M12 6Q8 3 2.5 5v14Q8 17 12 20q4-3 9.5-1V5Q16 3 12 6v14',
 download:'M12 3v12m-5-5 5 5 5-5M4 15v5h16v-5',reset:'M3 4v6h6M3 10a9 9 0 1 1 2 8',
 play:'M6 4q0-2 2-1l13 8q1.5 1 0 2L8 21q-2 1-2-1Z',pause:'M7.5 5v14m9-14v14',
 frame:'M4 9V4h5m6 0h5v5m0 6v5h-5m-6 0H4v-5',target:'M12 2v4m0 12v4M2 12h4m12 0h4M4 12a8 8 0 1 1 16 0a8 8 0 1 1-16 0M11 12h2',
 expand:'M4 10V4h6m4 16h6v-6M4 4l6 6m10 10-6-6',close:'m6 6 12 12M6 18 18 6'
};
const icon=k=>'<svg aria-hidden="true" viewBox="0 0 24 24"><path d="'+icons[k]+'" '+(k==='play'?'fill="currentColor"':k==='pause'?'stroke-width="4"':'')+'/></svg>';
for(const b of all('[data-icon]')){b.insertAdjacentHTML('afterbegin',icon(b.dataset.icon));if(b.title)b.setAttribute('aria-label',b.title)}
const canvas=$('art'),ctx=canvas.getContext('2d'),slider=$('slide'),sides=$('sides'),steps=$('steps');
const opts={palette:0,dots:false,point:true,origin:false,guide:false};
const clamp=(x,min,max)=>Math.min(max,Math.max(min,x)),fmt=x=>x<.0001?x.toExponential(2):x.toFixed(5);
let g=polygon(4),m=24,zoom=1,cx=0,cy=g.cy,s=1,width=1,height=1,playing=false,goal=0,start=0,t0=0,raf=0;
function draw(){
  s=render(g,m,opts,width,height,ctx,zoom,cx,cy);
  const j=m+g.n-1, num=v=>Math.abs(v)<.0000005?'0':String(+v.toFixed(6));
  $('stepInfo').hidden=!opts.guide||!m;
  if(opts.guide&&m)$('stepInfo').textContent='Step '+m+' ends at ('+num(g.X[j])+', '+num(g.Y[j])+')';
  $('scale').textContent=zoom<100?Math.round(zoom*100)+'%':Math.round(zoom).toLocaleString('en-US')+'×';
  $('in').disabled=zoom>=1048576;$('out').disabled=zoom<=.25;
}
function fit(){zoom=1;cx=0;cy=g.cy;draw()}
new ResizeObserver(()=>{
  width=canvas.clientWidth;height=canvas.clientHeight;
  const ratio=Math.min(devicePixelRatio||1,3);
  canvas.width=Math.round(width*ratio);canvas.height=Math.round(height*ratio);ctx.setTransform(ratio,0,0,ratio,0,0);draw();
}).observe(canvas);
function refresh(){
  const {n,lx,ly}=g,w=2*n-1;
  for(const b of all('#presets button'))b.setAttribute('aria-pressed',+b.dataset.n===n);
  for(const b of all('#colors button'))b.setAttribute('aria-pressed',+b.dataset.i===opts.palette);
  $('name').textContent=prettyName(n);
  $('coords').value=n===4?'(1/7, 1/7)':'('+fmt(lx)+', '+fmt(ly)+')';
  $('explain').textContent='The limit lies 1/'+w+' of the circumradius from the center, opposite the lower-left vertex.';
  $('personal').textContent='For this '+prettyName(n).toLowerCase()+', the limit is '+(n===4?'exactly (1/7, 1/7).':'approximately ('+fmt(lx)+', '+fmt(ly)+').');
  sides.value=n;updateCount()
}
function updateCount(){
  steps.value=m;slider.value=m;slider.style.setProperty('--value',100*m/slider.max+'%');
  $('count').textContent=m.toLocaleString('en-US')+(m===1?' iteration':' iterations');
  for(const b of all('[data-for]')){const el=$(b.dataset.for);b.disabled=+b.dataset.d>0?+el.value>=+el.max:+el.value<=+el.min}
  draw();
}
function stop(cancel=true){playing=false;cancelAnimationFrame(raf);if(cancel)goal=0;
  $('animate').innerHTML=icon('play')+(goal>m?'Resume':'Animate')}
function setN(n){stop();g=polygon(n);slider.max=Math.max(m,Math.min(100000,Math.max(48,n**3)));cx=0;cy=g.cy;zoom=1;refresh()}
function setM(v,keep=false){stop();m=v;if(!keep)slider.max=Math.min(100000,Math.max(g.n**3,48,v));updateCount()}
for(const el of [sides,steps]){
  const set=el===sides?setN:setM;
  el.onchange=()=>set(clamp(Math.round(el.value===''?(el===sides?g.n:m):+el.value),+el.min,+el.max));
  el.onkeydown=e=>{if(e.key==='Enter')el.blur()};
  el.onfocus=()=>el.select()
}
for(const b of all('[data-for]'))b.onclick=()=>{const el=$(b.dataset.for);el.value=+el.value+ +b.dataset.d;el.onchange()};
slider.oninput=()=>setM(+slider.value,true);
$('restart').onclick=()=>{setM(0);fit()};
function makeButton(id,label,action){
  const b=document.createElement('button');b.type='button';b.title=label;b.setAttribute('aria-label',label);b.onclick=action;$(id).appendChild(b);return b
}
for(const n of [3,4,5,6,8,12]){
  const b=makeButton('presets',prettyName(n)+' · '+n+' sides',()=>setN(n)),v=polygon(n);
  b.dataset.n=n;
  const k=(n===3?17.6:18.5)/Math.max(v.w,v.h);
  b.innerHTML='<svg viewBox="0 0 24 24"><polygon points="'+v.X.map((x,i)=>(12+x*k)+','+(12-(v.Y[i]-v.cy)*k)).join(' ')+'"/></svg>'
}
palettes.forEach(([label,ink,light,mid,deep],i)=>{
  const b=makeButton('colors',label,()=>{opts.palette=i;refresh()});b.dataset.i=i;
  b.style.setProperty('--swatch',light?'linear-gradient(135deg,'+light+' 0 32%,'+mid+' 32% 63%,'+deep+' 63%)':'linear-gradient(135deg,#fff 47%,#848b9c 48% 52%,#fff 53%)')
});
for(const k of ['guide','point','origin','dots']){$(k).checked=opts[k];$(k).onchange=()=>{opts[k]=$(k).checked;draw()}}
function tick(time){
 if(!playing)return;
 const v=Math.min(goal,start+Math.floor((time-t0)*Math.max(.004,goal/9500)));
 if(v!==m){m=v;updateCount()}
 if(m===goal)stop();else raf=requestAnimationFrame(tick)
}
$('animate').onclick=()=>{
 if(playing){stop(false);return}
 if(goal<=m){goal=m||Math.min(100000,Math.max(12,Math.ceil(g.n**3*.4)));slider.max=Math.max(goal,+slider.max);m=0}
 playing=true;start=m;t0=performance.now();$('animate').innerHTML=icon('pause')+'Pause';updateCount();raf=requestAnimationFrame(tick)
};
function magnify(f,x=width/2,y=height/2-9){
 const next=clamp(zoom*f,.25,1048576),k=(1-zoom/next)/s;
 cx+=(x-width/2)*k;cy-=(y-height/2+9)*k;zoom=next;draw()
}
$('in').onclick=()=>magnify(1.5);$('out').onclick=()=>magnify(1/1.5);
$('scale').onclick=$('fit').onclick=fit;
$('focus').onclick=()=>{opts.point=$('point').checked=true;cx=g.lx;cy=g.ly;zoom=clamp(zoom*4,4,1048576);draw()};
canvas.onwheel=e=>{e.preventDefault();magnify(Math.exp(-clamp(e.deltaY,-150,150)*.003),e.offsetX,e.offsetY)};
const fingers=new Map();
const span=()=>{const [p,q]=[...fingers.values()];return Math.hypot(p.x-q.x,p.y-q.y)};
canvas.onpointerdown=e=>{canvas.setPointerCapture(e.pointerId);fingers.set(e.pointerId,{x:e.offsetX,y:e.offsetY})};
canvas.onpointermove=e=>{
 if(!fingers.has(e.pointerId))return;
 const old=fingers.get(e.pointerId),x=e.offsetX,y=e.offsetY;
 const d=fingers.size===2?span():0;fingers.set(e.pointerId,{x,y});
 if(d){const [p,q]=[...fingers.values()];magnify(span()/d,(p.x+q.x)/2,(p.y+q.y)/2)}
 else{cx-=(x-old.x)/s;cy+=(y-old.y)/s;draw()}
};
canvas.onlostpointercapture=canvas.onpointerup=canvas.onpointercancel=e=>fingers.delete(e.pointerId);
canvas.ondblclick=e=>magnify(2,e.offsetX,e.offsetY);
canvas.onkeydown=e=>{if(e.key==='0')fit();if('+=-'.includes(e.key))magnify(e.key==='-'?2/3:1.5)};
$('expandView').onclick=()=>{
 const wide=document.body.classList.toggle('wide'),b=$('expandView');
 b.innerHTML=icon(wide?'close':'expand');b.title=wide?'Exit expanded view':'Expand drawing';b.setAttribute('aria-label',b.title);
};
window.addEventListener('keydown',e=>{if(e.key==='Escape'&&document.body.classList.contains('wide'))$('expandView').click()});
$('math').onclick=()=>{if(playing)stop(false);$('notes').showModal()};
$('closeNotes').onclick=()=>$('notes').close();
$('notes').onclick=e=>{if(e.target===$('notes'))$('notes').close()};
$('export').onclick=()=>{
 const blob=render(g,m,opts,1400,1400,null),a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download='midpoint-'+g.n+'-sides-'+m+'-steps.svg';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),30000)
};
refresh();
