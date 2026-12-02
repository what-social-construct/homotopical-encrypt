export function mountProjection(canvas, turn) {
  const ctx = canvas.getContext("2d");
  if (!ctx) return;
  const reduced = window.matchMedia("(prefers-reduced-motion: reduce)");
  let angle = -.63, frame = 0;
  const end = 3;
  function draw() {
    const {width, height} = canvas.getBoundingClientRect();
    if (!width || !height) return;
    const dpr = Math.min(window.devicePixelRatio || 1, 2.5);
    canvas.width = Math.round(width * dpr); canvas.height = Math.round(height * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    const cos = Math.cos(angle), sin = Math.sin(angle), tilt = .46;
    // Orthonormal axes on the graph y=u+v and along its normal (-1,-1,1).
    function raw(u, v, n = 0) {
      const a = (u-v) / Math.sqrt(2), b = (u+v) * Math.sqrt(1.5);
      return [a*cos-b*sin, (a*sin+b*cos)*tilt - n*Math.sqrt(1-tilt**2)];
    }
    const corners = [[-end,-end],[-end,end],[end,end],[end,-end]];
    const base = corners.map(c => raw(...c));
    const target = raw(1,1,Math.sqrt(3));
    const xs=base.map(c=>c[0]), ys=base.map(c=>c[1]);
    const scale=Math.min((width*.9)/(Math.max(...xs)-Math.min(...xs)),(height-84)/(Math.max(...ys)-Math.min(...ys)));
    const ox=width*.50, oy=height*.55;
    const p=(u,v,n=0)=>{const [x,y]=raw(u,v,n);return [ox+scale*x,oy+scale*y];};
    function line(a,b,color,lw=1,dash=[]) {ctx.beginPath();ctx.setLineDash(dash);ctx.strokeStyle=color;ctx.lineWidth=lw;ctx.moveTo(...a);ctx.lineTo(...b);ctx.stroke();ctx.setLineDash([]);}
    function dot(a,r,color) {ctx.fillStyle=color;ctx.beginPath();ctx.arc(...a,r,0,2*Math.PI);ctx.fill();}
    ctx.clearRect(0,0,width,height);
    for(let x=10;x<width;x+=20)for(let y=10;y<height;y+=20)dot([x,y],.65,"#a2d2c01e");
    const planeGradient=ctx.createLinearGradient(width*.15,0,width*.84,height);
    planeGradient.addColorStop(0,"#609a880b");planeGradient.addColorStop(.55,"#60cbb52b");planeGradient.addColorStop(1,"#89cfb011");
    ctx.fillStyle=planeGradient;ctx.beginPath();corners.forEach(([u,v],i)=>{if(!i)ctx.moveTo(...p(u,v));else ctx.lineTo(...p(u,v));});ctx.closePath();ctx.fill();
    for(let i=-end;i<=end;i++){
      let col=i===0?"#97dacbaf":"#8bc8b876";
      line(p(-end,i),p(end,i),col,i===0?1.1:.85);
      line(p(i,-end),p(i,end),col,i===0?1.1:.85);
      // Put continuations outside the integer patch in fading dashed strokes.
      for(const sign of [-1,1]){
        line(p(i,sign*end),p(i,sign*(end+.73)),"#89b7a847",.8,[2,4]);
        line(p(sign*end,i),p(sign*(end+.73),i),"#89b7a847",.8,[2,4]);
      }
    }
    for(let i=-end;i<=end;i++)for(let j=-end;j<=end;j++){
      const point=p(i,j);const fade=(Math.abs(i)+Math.abs(j))/12;
      dot(point,2.6,"rgba(133,222,199,"+(.95-fade)+")");
      if((i+j)%2===0)dot(point,1.1,"#bbeddd");
    }
    const h=p(1,1), b=[ox+scale*target[0],oy+scale*target[1]];
    line(b,h,"#ffc08e",1.75,[4,4]);
    const g=ctx.createRadialGradient(...b,0,...b,13);g.addColorStop(0,"#efb47c84");g.addColorStop(1,"#efb47c00");dot(b,13,g);
    dot(b,5.2,"#f8b17d");dot(b,2,"#ffe2bd");
    dot(h,6.6,"#baf2dc");dot(h,3.5,"#2f9e85");
    ctx.font="italic 21px STIX, Georgia, serif";ctx.fillStyle="#ffd1a7";ctx.fillText("b",b[0]+11,b[1]-4);
    ctx.fillStyle="#bcf8db";ctx.fillText("h",h[0]+10,h[1]+9);
    const mid=[(b[0]+h[0])/2,(b[1]+h[1])/2];ctx.font="italic 15px STIX, Georgia, serif";ctx.fillStyle="#e7bb8c";ctx.fillText("r",mid[0]-13,mid[1]+3);
    // The angle mark is drawn in the plane of the normal and the first lattice vector.
    const u=p(1.2,1),hn=p(1,1,.22),corner=p(1.2,1,.22);
    line(u,corner,"#e4dfb59c",.9);line(corner,hn,"#e4dfb59c",.9);
  }
  turn.addEventListener("click",()=>{
    cancelAnimationFrame(frame);
    const start=angle, goal=start+Math.PI/3;
    if(reduced.matches){angle=goal;draw();return;}
    const time=performance.now();
    function move(t){const u=Math.min(1,(t-time)/410);angle=start+(goal-start)*(1-(1-u)**3);draw();if(u<1)frame=requestAnimationFrame(move);}
    frame=requestAnimationFrame(move);
  });
  new ResizeObserver(draw).observe(canvas);
  document.fonts.ready.then(draw);draw();
}
