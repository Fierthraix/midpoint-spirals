const assert=require('assert/strict');
const vm=require('vm'), fs=require('fs');
const {polygon,render}=vm.runInNewContext(fs.readFileSync('viewer/drawing.js','utf8')+'; ({polygon,render})',{Blob});
const P=polygon(4);
P.ensure(10)
assert.equal(JSON.stringify(P.X.slice(0,9)),JSON.stringify([-1,-1,1,1,-1,0,1,0,-.5]))
assert.equal(JSON.stringify(P.Y.slice(0,9)),JSON.stringify([-1,1,1,-1,0,1,0,-.5,.5]))
assert(P.lx===1/7 && P.ly===1/7)
let err=0,err2=0,err3=0;
for(let n=3;n<=80;n++){
 const g=polygon(n), {X,Y,lx,ly}=g,W=2*n-1;
 g.ensure(100000);
 for(let start of [0,1,2,n-1,n,2*n,1000,99998]){
  const sum=V=>V.slice(start,start+n).reduce((x,y)=>x+2*y,-V[start])/W;
  err=Math.max(err,Math.hypot(sum(X)-lx,sum(Y)-ly));
 }
 let energy=0,tot=0;
 for(let i=n-1;i<X.length-1;i++){
   let dx=X[i+1]-X[i],dy=Y[i+1]-Y[i];tot+=dx*dx+dy*dy;
   if(n===3 && i+8<X.length)err3=Math.max(err3,Math.hypot(X[i+8]-lx-(X[i]-lx)/16,Y[i+8]-ly-(Y[i]-ly)/16));
 }
 const last=X.length-1; g.ensure(100000+n-1);
 for(let i=last;i<X.length;i++)energy+=(i===last?1:2)*((X[i]-lx)**2+(Y[i]-ly)**2);
 const goal=2*(W-1/W)*(1+Math.tan(Math.PI/n)**2)-(n-1)*(2*Math.tan(Math.PI/n))**2;
 err2=Math.max(err2,Math.abs(tot+2*energy-goal));
 if(n===4)assert(Math.abs(tot-108/7)<1e-12);
}
console.log({maxCentroidError:err,maxEnergyError:err2,maxTriangleError:err3});
assert(err<1e-12&&err2<1e-8&&err3<1e-13)
for(let n of [100,391,10000]){const g=polygon(n);g.ensure(100000);assert(g.X.every(Number.isFinite));}
console.log("78 polygon orders, 100,000 steps each, plus high-order tests passed.");
