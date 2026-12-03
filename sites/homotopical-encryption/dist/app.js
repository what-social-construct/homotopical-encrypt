import { terms, primer } from "./terms.js";
import { mountProjection } from "./projection.js";

mountProjection(document.querySelector("#plane"), document.querySelector("#turn-plane"));
const byId = id => document.getElementById(id);
byId("primer-text").textContent=primer.body;
byId("primer-example").textContent=primer.example;
const source=byId("primer-source");source.href=primer.url;source.textContent=primer.sourceTitle;

const contraction=byId("contraction-time");
function drawInterval(){
  const t=contraction.valueAsNumber, end=1-t;
  document.querySelector(".interval-image").style.width=(100*end)+"%";
  byId("contraction-value").value=t.toFixed(2);
  const range=end===0?"the single point 0":end===1?"the entire interval [0, 1]":"the interval [0, "+end.toFixed(2)+"]";
  byId("contraction-reading").textContent="At t = "+t.toFixed(2)+", the image is "+range+".";
  contraction.setAttribute("aria-valuetext",t.toFixed(2)+", image is "+range);
}
contraction.addEventListener("input",drawInterval);drawInterval();

function make(tag, text, className) {
  const node=document.createElement(tag);
  if(text)node.textContent=text;
  if(className)node.className=className;
  return node;
}
function primerLink(term){
  if(term==="homotopy"){
    const link=make("a","Open the homotopy primer","text-link primer-link");
    link.href="#homotopy-primer";
    return link;
  }
  if(term==="sheaf"||term==="cochain"){
    const link=make("a","Open the sheaf primer","text-link primer-link");
    link.href="#background";
    return link;
  }
}
for(const [key,item] of Object.entries(terms)){
  const details=make("details");
  const summary=make("summary",item.title);
  const plus=make("i",null,"plus");plus.setAttribute("aria-hidden","true");summary.append(plus);
  details.append(summary,make("p",item.body));
  const link=make("a","Read the source","text-link");link.href=item.source;details.append(link);
  const related=primerLink(key);
  if(related)details.append(related);
  byId("terms-list").append(details);
}

let active=null, panel=null;
function closeTerm(returnFocus=false){
  if(!active)return;
  const origin=active;
  active.setAttribute("aria-expanded","false");panel.hidden=true;
  active=null;panel=null;
  if(returnFocus)origin.focus({preventScroll:true});
}
function positionTerm(){
  if(!active)return;
  const rect=active.getBoundingClientRect();
  if(rect.bottom<0||rect.top>window.innerHeight){closeTerm();return;}
  const box=panel.getBoundingClientRect();
  const x=Math.min(Math.max(12,rect.left),window.innerWidth-box.width-12);
  let y=rect.bottom+8;
  if(y+box.height>window.innerHeight-12)y=rect.top-box.height-8;
  panel.style.left=Math.max(12,x)+"px";panel.style.top=Math.max(12,y)+"px";
}
document.querySelectorAll(".paragraph").forEach(para=>{
  const pop=para.querySelector(".term-panel");
  pop.id=para.id+"-definition";pop.setAttribute("role","region");
  pop.setAttribute("aria-labelledby",pop.id+"-heading");
  para.querySelectorAll(".term").forEach(button=>{
    button.type="button";button.setAttribute("aria-expanded","false");button.setAttribute("aria-controls",pop.id);
    button.addEventListener("click",()=>{
      if(button===active){closeTerm();return;}
      closeTerm();active=button;panel=pop;
      const def=terms[button.dataset.term],title=make("h3",def.title);
      title.id=pop.id+"-heading";
      const close=make("button","×","close-tip");close.type="button";close.setAttribute("aria-label","Close definition");
      close.addEventListener("click",()=>closeTerm(true));
      const link=make("a","Read the source","text-link");link.href=def.source;
      panel.replaceChildren(title,make("p",def.body),link,close);
      const related=primerLink(button.dataset.term);
      if(related)panel.insertBefore(related,link);
      button.setAttribute("aria-expanded","true");panel.hidden=false;positionTerm();
      if(button.matches(":focus-visible"))close.focus({preventScroll:true});
    });
  });
});
document.addEventListener("click",event=>{if(active&&!active.contains(event.target)&&!panel.contains(event.target))closeTerm();});
document.addEventListener("keydown",event=>{if(event.key==="Escape"&&active){event.preventDefault();closeTerm(true);}});
window.addEventListener("resize",positionTerm);window.addEventListener("scroll",positionTerm,{passive:true});

for(const [id, module, entry] of [
  ["one-bit", "./one-bit.js", "mountOneBit"],
  ["fold", "./fold.js", "mountFold"],
  ["distance", "./distance.js", "mountDistance"]
]){
  const details=byId(id);
  let pending=false;
  const ensureFigure=async()=>{
    if(!details.open||pending)return;
    pending=true;
    try{const mod=await import(module);mod[entry](byId(id+"-mount"));}
    catch(error){pending=false;byId(id+"-mount").textContent="The figure could not load. Close and reopen it to retry.";console.error(error);}
  };
  details.addEventListener("toggle",ensureFigure);ensureFigure();
}
function revealTarget(hash=location.hash){
  const target=byId(hash.slice(1));
  if(target?.matches("details")){
    target.open=true;
    return target;
  }
}
window.addEventListener("hashchange",()=>revealTarget());
document.addEventListener("click",event=>{
  const link=event.target.closest('a[href^="#"]');
  if(!link||event.defaultPrevented||event.ctrlKey||event.metaKey||event.shiftKey||event.altKey)return;
  const details=revealTarget(link.hash);
  const menu=link.closest(".mobile-menu");
  if(menu)menu.open=false;
  if(details){
    closeTerm();
    requestAnimationFrame(()=>details.querySelector("summary").focus({preventScroll:true}));
  }
});
revealTarget();
const guide=Array.from(document.querySelectorAll(".guide nav a"));
function currentSection(){
  const chosen=guide.reduce((last,a)=>byId(a.hash.slice(1)).getBoundingClientRect().top<window.innerHeight*.38?a:last,guide[0]);
  for(const a of guide){a.classList.toggle("active",a===chosen);if(a===chosen)a.setAttribute("aria-current","location");else a.removeAttribute("aria-current");}
}
window.addEventListener("scroll",currentSection,{passive:true});currentSection();
