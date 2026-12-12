
const $=s=>document.querySelector(s),esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const S={nodes:[],links:[],cfg:{satMs:120},seq:1,mc:1};
let sel=null,lkOn=false,lkFrom=null,drag=null,MSGS=[],MT={},curJ=0,JID=0,vw='src',lastTxt='';
const PL={steps:[],idx:-1,run:0,spd:1,playing:false};
const N=id=>S.nodes.find(n=>n.id===id),LK=id=>S.links.find(l=>l.id===id);
const ICO={pc:'<rect x="3" y="4" width="18" height="12" rx="2"/><path d="M9 20h6M12 16v4"/>',
 sw:'<rect x="2.5" y="8" width="19" height="9" rx="2"/><path d="M6.5 11.5v2.5M10.5 11.5v2.5M14.5 11.5v2.5M18 11.5v2.5M7 5l-2.5 3M17 5l2.5 3"/>',
 rt:'<rect x="3" y="14" width="18" height="6" rx="2"/><path d="M7 14V9M17 14V9M7.5 17h.01M11 17h.01M9.6 6.8a3.5 3.5 0 0 1 4.8 0M11 8.8a1.6 1.6 0 0 1 2 0"/>',
 sat:'<path d="M12 7l5 5-5 5-5-5zM4 4l3 3M20 4l-3 3"/>'};
const MED={cu:['Ethernet copper cable','Electrical voltages (+5 V = 1, -5 V = 0)','-'],fb:['Optical fiber','Light pulses (ON = 1, OFF = 0)','-'],wf:['Wi-Fi (air)','Radio waves (one frequency = 1, another = 0)','-'],sat:['Satellite radio (Ku-band)','Radio signal','10 Mbps']};
const delay=l=>l.d!=null?+l.d:l.m==='sat'?S.cfg.satMs:{cu:.1,fb:5,wf:2}[l.m];
/* ---------- helpers ---------- */
const ip2n=s=>s.split('.').reduce((a,x)=>a*256+(+x),0),n2ip=n=>[n>>>24,n>>>16&255,n>>>8&255,n&255].join('.');
const okip=s=>/^\d{1,3}(\.\d{1,3}){3}$/.test(s||'')&&s.split('.').every(x=>x<=255);
const mlen=m=>ip2n(m).toString(2).replace(/0/g,'').length,net=(ip,m)=>(ip2n(ip)&ip2n(m))>>>0,same=(a,b,m)=>net(a,m)===net(b,m);
const hx=b=>[...b].map(x=>x.toString(16).padStart(2,'0')).join(' '),bn=b=>[...b].map(x=>x.toString(2).padStart(8,'0')).join(' ');
const u16=n=>[n>>8&255,n&255],u32=n=>[n>>>24,n>>>16&255,n>>>8&255,n&255],ipb=s=>s.split('.').map(Number),macb=m=>m.split(':').map(x=>parseInt(x,16));
const h16=n=>'0x'+n.toString(16).padStart(4,'0');
function csum(b){let s=0;for(let i=0;i<b.length;i+=2)s+=(b[i]<<8)|(b[i+1]||0);while(s>>16)s=(s&65535)+(s>>16);return ~s&65535}
function crc32(b){let c=0xffffffff;for(const x of b){c^=x;for(let k=0;k<8;k++)c=c&1?(c>>>1)^0xedb88320:c>>>1}return(~c)>>>0}
const mac=()=>{const v=S.mc++;return '02:00:5e:00:'+(v>>8&255).toString(16).padStart(2,'0')+':'+(v&255).toString(16).padStart(2,'0')};
const port=(n,id)=>'Fa0/'+(S.links.filter(l=>l.a===n.id||l.b===n.id).findIndex(l=>l.id===id)+1);
const sub=f=>okip(f.ip)&&okip(f.mask)?n2ip(net(f.ip,f.mask))+'/'+mlen(f.mask):'unset';
/* ---------- frame builder ---------- */
function build(m){let body;
 {const l=m.l4,ip=m.ip,t=l.k==='tcp',pr=t?6:17;
  const data=[...m.pay];
  const len=(t?20:8)+data.length;
  const h=t?[...u16(l.sp),...u16(l.dp),...u32(l.seq),...u32(l.ack),0x50,l.fl,...u16(65535),0,0,0,0]:[...u16(l.sp),...u16(l.dp),...u16(len),0,0];
  let c=csum([...ipb(ip.src),...ipb(ip.dst),0,pr,...u16(len),...h,...data]);if(!t&&!c)c=65535;
  const ci=t?16:6;h[ci]=c>>8;h[ci+1]=c&255;l.csum=c;l.len=len;
  const tl=20+len,ih=[0x45,0,...u16(tl),...u16(ip.id&65535),0x40,0,ip.ttl,pr,0,0,...ipb(ip.src),...ipb(ip.dst)];
  const ic=csum(ih);ih[10]=ic>>8;ih[11]=ic&255;ip.csum=ic;ip.tl=tl;body=[...ih,...h,...data];m.eth.type=0x0800}
 const f=[...macb(m.eth.dst),...macb(m.eth.src),...u16(m.eth.type),...body];while(f.length<60)f.push(0);
 m.fcs=crc32(f);f.push(...u32(m.fcs).reverse());m.bytes=Uint8Array.from(f);return m}
function ethL(m){const e=m.eth;return{n:'L2 Data Link',p:'Ethernet frame',f:[['Destination address (MAC)',e.dst],['Source address (MAC)',e.src],['Type','0x0800 (IP)'],['Frame length',m.bytes.length+' bytes'],['CRC','0x'+m.fcs.toString(16).padStart(8,'0')]]}}
function layers(m,up){
 const l=m.l4,ip=m.ip,t=l.k==='tcp',L=[];
 L.push({n:'L5 Application',p:'Message',f:[['Payload length',m.pay.length+' B'],['Payload (UTF-8 hex)',hx(m.pay).slice(0,90)]]});
 const tf=[['Source Port (ephemeral)',l.sp],['Destination Port (well-known)',l.dp]];
 if(t)tf.push(['Sequence Number',l.seq],['Acknowledgment Number',l.ack]);
 L.push({n:'L4 Transport',p:t?'TCP segment':'UDP user datagram',f:tf});
 if(up==='t')return L;
 L.push({n:'L3 Network',p:'IP packet',f:[['Source IP',ip.src],['Destination IP',ip.dst]]});
 L.push(ethL(m));return L}
/* ---------- topology logic ---------- */
const ok=(l,mode)=>{const A=N(l.a),B=N(l.b);if(mode==='terr'&&(A.t==='sat'||B.t==='sat'))return 0;if(mode==='sat'&&A.t==='rt'&&B.t==='rt')return 0;return 1};
function peers(nid,ii,mode){const out=[],seen=new Set([nid]),q=[];
 for(const l of S.links){if(!ok(l,mode))continue;const o=l.a===nid&&l.ai===ii?[l.b,l.bi]:l.b===nid&&l.bi===ii?[l.a,l.ai]:null;if(o)q.push({n:o[0],i:o[1],p:[nid,o[0]],ls:[l.id]})}
 while(q.length){const c=q.shift();if(seen.has(c.n))continue;seen.add(c.n);const n=N(c.n);
  if(n.t==='sw'||n.t==='sat'){for(const l of S.links){if(!ok(l,mode)||l.id===c.ls[c.ls.length-1])continue;const o=l.a===c.n?l.b:l.b===c.n?l.a:null;if(o&&!seen.has(o))q.push({n:o,i:l.a===c.n?l.bi:l.ai,p:[...c.p,o],ls:[...c.ls,l.id]})}}else out.push(c)}
 return out}
function routes(mode){const R={},rts=S.nodes.filter(n=>n.t==='rt');
 for(const r of rts){R[r.id]=[];r.ifs.forEach((f,i)=>{if(okip(f.ip)&&okip(f.mask)&&S.links.some(l=>ok(l,mode)&&((l.a===r.id&&l.ai===i)||(l.b===r.id&&l.bi===i))))R[r.id].push({net:net(f.ip,f.mask),m:mlen(f.mask),mk:f.mask,ifi:i,via:null,met:0})})}
 for(let k=0;k<12;k++){let ch=0;
  for(const r of rts)r.ifs.forEach((f,i)=>{if(!okip(f.ip))return;for(const p of peers(r.id,i,mode)){const s=N(p.n);if(s.t!=='rt')continue;const g=s.ifs[p.i];if(!okip(g.ip)||!same(f.ip,g.ip,f.mask))continue;
   for(const e of R[s.id]){const ex=R[r.id].find(x=>x.net===e.net&&x.m===e.m);if(!ex){R[r.id].push({net:e.net,m:e.m,mk:e.mk,ifi:i,via:g.ip,met:e.met+1});ch=1}else if(ex.met>e.met+1){Object.assign(ex,{ifi:i,via:g.ip,met:e.met+1});ch=1}}}});
  if(!ch)break}
 return R}
/* ---------- simulation planner ---------- */
function plan(o){
 const st=[],src=N(o.src),dst=N(o.dst),R=routes(o.mode),rd=()=>Math.random()*4294967296>>>0;let T=0;
 const P=x=>{T+=x.dt||0;x.t=T;st.push(x);return x};
 const fail=(n,why)=>{P({node:n.id,title:'Delivery failed',cur:'—',dec:[['Reason',why]],fail:1});return{st,ok:0}};
 const sf=src.ifs[0],df=dst.ifs[0];
 if(!okip(sf.ip)||!okip(df.ip))return fail(src,'IP address not configured on source or destination');
 const by=new TextEncoder().encode(o.text);
 P({node:src.id,title:'Application: UTF-8 encoding',cur:'L5',lay:[{n:'L5 Application',p:'WhatsApp-style message',f:[['From',src.name],['To',dst.name],['Message',o.text],['UTF-8 bytes',by.length],['UTF-8 hex',hx(by)]]}]});
 if(o.dns)P({node:src.id,title:'Application: DNS lookup',cur:'L5',lay:[{n:'L5 Application',p:'DNS: name to IP address',f:[['Name',dst.name.toLowerCase().replace(/\W+/g,'-')+'.chat.local'],['IP address',df.ip]]}]});
 const mss=Math.max(4,o.mss|0||1460),segs=[];
 if(o.proto==='udp')segs.push(by);else for(let i=0;i<by.length;i+=mss)segs.push(by.slice(i,i+mss));
 const sp=49152+rd()%16000,isn=rd(),ssn=rd();let off=0,IDC=rd()&32767;
 const ctx={hop:0,lose:-1};
 function l2send(p,ls,m,x){
  for(let i=1;i<p.length;i++){
   const n=N(p[i]),l=LK(ls[i-1]),dt=delay(l),dec=[];let title,cur='L1 Physical';
   if(x.data){if(ctx.lose===ctx.hop){P({node:p[i-1],from:p[i-1],to:p[i],lost:1,lk:l.id,dt,title:'Frame lost on link (simulated)',cur,m,md:l.m,dec:[['Link',N(p[i-1]).name+' → '+n.name],['Result','Delivery not acknowledged']]});return 0}ctx.hop++}
   if(n.t==='sw'){const t=MT[n.id]||(MT[n.id]={}),pn=port(n,l.id),kn=t[m.eth.dst];t[m.eth.src]=pn;
    dec.push(['Reads','Destination MAC '+m.eth.dst],['Forwards only to port',ls[i]?port(n,ls[i]):pn],['Layers used','2 (Data link, Physical)']);title='Switch: forwards the frame by MAC address';cur='L2 Data Link'}
   else if(n.t==='sat'){dec.push(['Role','Bent-pipe relay'],['Uplink received from',N(p[i-1]).name],['Downlink','To destination ground station']);title='Satellite: uplink received, forwarding downlink'}
   else{const ii=l.a===n.id?l.ai:l.bi,f=n.ifs[ii],bc=m.eth.dst==='ff:ff:ff:ff:ff:ff';
    dec.push(['Ingress',N(p[i-1]).t==='sat'?'Downlink on eth'+ii:'eth'+ii],['Destination MAC',bc?'broadcast, accepted':m.eth.dst===f.mac?'match, accepted':'no match, dropped'],['Medium',MED[l.m][0]]);
    title='Frame received: '+n.name;if(n.t==='rt')dec.push(['Layers used','3 (Network, Data link, Physical)'])}
   P({node:n.id,from:p[i-1],lk:l.id,dt,title,cur,m,md:l.m,dec})}
  return 1}
 function resolve(at,ifi,nh){const pr=peers(at.id,ifi,o.mode).find(p=>{const g=N(p.n).ifs[p.i];return g&&g.ip===nh});
  if(!pr)return null;const t=N(pr.n),tf=t.ifs[pr.i],base={path:pr.p,ls:pr.ls,t:pr.n};
  return{...base,mac:tf.mac}}
 function route(at,ttl){const d=df.ip;
  if(at.t==='pc'){const f=at.ifs[0];
   if(same(f.ip,d,f.mask))return{ifi:0,nh:d,dec:[['Source subnet',sub(f)],['Destination in subnet','yes, local delivery'],['Next hop',d]]};
   if(okip(at.gw)&&same(f.ip,at.gw,f.mask))return{ifi:0,nh:at.gw,dec:[['Source subnet',sub(f)],['Destination in subnet','no, use default gateway'],['Default gateway',at.gw]]};return null}
  let b=null;for(const e of R[at.id]||[])if(((ip2n(d)&ip2n(e.mk))>>>0)===e.net&&(!b||e.m>b.m))b=e;
  return b?{ifi:b.ifi,nh:b.via||d,dec:[['Routing table match',n2ip(b.net)+'/'+b.m],['Route',b.via?'via '+b.via:'directly connected'],['Egress','eth'+b.ifi],['Next hop',b.via||d]]}:null}
 function travel(k,att){const pay=segs[k],t=o.proto;
  const l4=t==='tcp'?{k:'tcp',sp,dp:443,seq:(isn+1+off)>>>0,ack:(ssn+1)>>>0,fl:0x18}:{k:'udp',sp,dp:443};
  let m=build({eth:{dst:'00:00:00:00:00:00',src:sf.mac},ip:{src:sf.ip,dst:df.ip,ttl:64,id:IDC++},l4,pay});
  P({node:src.id,title:'Transport: '+t.toUpperCase()+(segs.length>1?' segment '+(k+1)+'/'+segs.length:(t==='tcp'?' segment':' datagram')),cur:'L4 Transport',lay:layers(m,'t'),dec:att?[['Attempt',att+1]]:undefined});
  let at=src,first=1;
  for(let h=0;h<16;h++){
   if(!first){m.ip.ttl--;if(m.ip.ttl<1){P({node:at.id,title:'TTL expired, packet dropped',cur:'L3 Network',m,dec:[['TTL',0]]});return'drop'}}
   const rt=route(at,m.ip.ttl);if(!rt){fail(at,at.t==='pc'?'No default gateway for off-link destination':'No route to '+df.ip);return'drop'}
   const f=at.ifs[rt.ifi];
   P({node:at.id,title:first?'Network: next-hop selection':'Router: lookup and forward',cur:'L3 Network',m,dec:rt.dec});
   const r=resolve(at,rt.ifi,rt.nh);if(!r){fail(at,'Next hop '+rt.nh+' is not reachable from eth'+rt.ifi+' (not connected, or different subnet)');return'drop'}
   m=build({eth:{dst:r.mac,src:f.mac},ip:{...m.ip},l4:{...m.l4},pay});
   P({node:at.id,title:'Data Link: Ethernet frame built',cur:'L2 Data Link',m,dec:[['Next hop IP',rt.nh],['Destination MAC',r.mac],['Source MAC',f.mac],['Egress','eth'+rt.ifi]]});
   if(!l2send(r.path,r.ls,m,{data:1}))return'lost';
   at=N(r.t);first=0;
   if(at.id===dst.id){
    P({node:dst.id,title:'Decapsulation: L2 → L3 → L4 verified',cur:'L2 Data Link',m,dec:[['CRC',crc32(m.bytes.slice(0,-4))===m.fcs?'valid':'invalid'],['Destination MAC','match'],['Destination IP','match'],...(t==='tcp'?[['Seq accepted',m.l4.seq],['ACK returned',(m.l4.seq+pay.length)>>>0]]:[])]});
    return'ok'}}
  fail(at,'Hop limit reached');return'drop'}
 for(let k=0;k<segs.length;k++){
  for(let att=0;;att++){ctx.hop=0;ctx.lose=(o.loss&&k===0&&att===0)?1:-1;
   const r=travel(k,att);if(r==='ok')break;if(r==='drop')return{st,ok:0};
   if(o.proto==='udp'){P({node:src.id,title:'UDP datagram not delivered',cur:'L4 Transport',dec:[['Retransmission','None (UDP)']]});return{st,ok:0}}
   P({node:src.id,dt:200,title:'No acknowledgment: TCP retransmits the lost segment',cur:'L4 Transport',dec:[['Timer','200 ms (simulated)'],['Retransmission #',att+1]]})}
  off+=segs[k].length}
 const all=new Uint8Array(by.length);let p=0;for(const s of segs){all.set(s,p);p+=s.length}
 P({node:dst.id,title:'Reassembly and UTF-8 decoding',cur:'L5',deliver:1,lay:[{n:'L5 Application',p:'WhatsApp-style message',f:[['Segments',segs.length],['Bytes',all.length],['UTF-8 hex',hx(all)],['Decoded',new TextDecoder().decode(all)]]}]});
 return{st,ok:1}}
/* ---------- rendering ---------- */
function draw(){let h='';const rg={};S.nodes.forEach(n=>(rg[n.rg||'']=rg[n.rg||'']||[]).push(n));
 for(const[r,a]of Object.entries(rg)){if(!r)continue;const x0=Math.min(...a.map(n=>n.x))-55,x1=Math.max(...a.map(n=>n.x))+55,y0=Math.min(...a.map(n=>n.y))-50,y1=Math.max(...a.map(n=>n.y))+70;
  h+=`<rect class="rg" x="${x0}" y="${y0}" width="${x1-x0}" height="${y1-y0}" rx="14"/><text class="rl" x="${x0+8}" y="${y0+16}">${esc(r)}</text>`}
 for(const l of S.links){const A=N(l.a),B=N(l.b),c=`x1="${A.x}" y1="${A.y}" x2="${B.x}" y2="${B.y}"`;h+=`<line class="lk ${l.m} ${sel&&sel.id===l.id?'sel':''}" ${c}/><line class="hit" data-l="${l.id}" ${c}/>`}
 const cur=PL.steps[PL.idx];
 for(const n of S.nodes)h+=`<g class="nd ${cur&&cur.node===n.id?'on':''} ${sel&&sel.id===n.id?'sel':''} ${lkFrom===n.id?'lf':''}" data-n="${n.id}" transform="translate(${n.x},${n.y})"><circle r="26"/><g class="ico" transform="translate(-17,-17) scale(1.42)">${ICO[n.t]}</g><text class="nl" y="46">${esc(n.name)}</text>${n.t==='pc'?`<text class="ip" y="59">${esc(n.ifs[0].ip)}</text>`:''}</g>`;
 $('#gl').innerHTML=h}
const rows=a=>'<table>'+a.map(r=>`<tr><td>${esc(r[0])}</td><td>${esc(r[1])}</td></tr>`).join('')+'</table>';
function clearJourney(){pause();PL.steps=[];PL.idx=-1;tlR();tok(0,0,0);show()}
function sumR(){const st=PL.steps,e=$('#sum');if(!st.length){e.innerHTML='';return}
 const hops=st.filter(s=>s.from&&!s.lost),A0=hops.length&&hops[0].from,trips=[];let cur=[];
 hops.forEach(s=>{if(s.from===A0&&cur.length){trips.push(cur);cur=[]}if(!cur.length)cur.push(s.from);cur.push(s.node)});trips.push(cur);
 const dst=(st.find(s=>s.deliver)||{}).node,path=trips.find(t=>t[t.length-1]===dst)||trips.reduce((a,b)=>b.length>a.length?b:a,[]);
 const ok=st.some(s=>s.deliver),fr=st.filter(s=>s.title.startsWith('Data Link')).length,re=st.filter(s=>s.title.startsWith('No acknowledgment')).length;
 e.innerHTML=`<div class="sm"><b>Journey summary</b><span>Path: ${path.map(id=>esc((N(id)||{}).name||'?')).join(' → ')}</span><span>Hops: ${Math.max(0,path.length-1)}</span><span>Frames built: ${fr}</span>${re?`<span>Retransmissions: ${re}</span>`:''}<span>Time: ${st[st.length-1].t.toFixed(1)} ms</span><span class="${ok?'g':'r'}">${ok?'Delivered':'Not delivered'}</span></div>`}
function show(){const s=PL.steps[PL.idx],I=$('#insp');draw();chatR();sumR();
 [...document.querySelectorAll('.chip')].forEach((c,i)=>{c.classList.toggle('on',i===PL.idx);if(i===PL.idx)c.scrollIntoView({block:'nearest',inline:'center'})});
 $('#log').innerHTML=PL.steps.slice(0,PL.idx+1).map(x=>`[${x.t.toFixed(1)} ms] ${esc((N(x.node)||{}).name)}: ${esc(x.title)}`).join('<br>');
 if(!s){I.innerHTML='<div class="m">Idle. Send a message to start.</div>';return}
 const lay=s.lay||(s.m?layers(s.m):[]),c=(s.cur||'').slice(0,2);
 let h=`<div><span class="tag">Step ${PL.idx+1}/${PL.steps.length}</span><span class="tag">${esc(s.cur||'')}</span><span class="tag">t = ${s.t.toFixed(1)} ms</span></div><h4 style="margin-top:6px">${esc(s.title)} @ ${esc((N(s.node)||{}).name)}</h4>`;
 if(s.dec)h+=`<div class="ly">${rows(s.dec)}</div>`;
 for(const L of lay)h+=`<div class="ly ${L.n.slice(0,2)===c?'a':''}"><h4>${L.n} · ${esc(L.p)}</h4>${rows(L.f)}</div>`;
 if(s.m){const m=s.m,b=m.bytes,pl=m.pay;
  if(s.md){const md=MED[s.md],all=[...b],bits=all.map(x=>x.toString(2).padStart(8,'0')).join('');
   h+=`<div class="ly ${c==='L1'?'a':''}"><h4>L1 Physical · ${md[0]}</h4>${rows([['Signal',md[1]],['Address','None (no addresses at this layer)'],['Frame size',all.length+' bytes = '+all.length*8+' bits']])}<div class="m">Bitstream (MSB first per byte)</div><code>${bits.slice(0,320)}${bits.length>320?' …':''}</code></div>`}
  if(pl){h+=`<div class="m">Payload (Hexadecimal)</div><code>${hx(pl)||'—'}</code><div class="m">Payload (Binary)</div><code>${bn(pl)||'—'}</code>`}
  h+=`<div class="m">Frame (Hexadecimal)</div><code>${hx(b.slice(0,96))}${b.length>96?' …':''}</code>`}
 I.innerHTML=h}
function tlR(){$('#tl').innerHTML=PL.steps.map((s,i)=>`<button class="chip ${s.fail||s.lost?'x':''}" data-i="${i}">${i+1}. ${esc(s.title.split(':')[0].slice(0,18))}</button>`).join('')}
const deliv=m=>m.ok===0?0:m.j===curJ?PL.idx>=m.di:1;
function chatR(){const a=$('#src').value,b=$('#dst').value,V=vw==='src'?a:b,Pr=vw==='src'?b:a;
 $('#ch').textContent=((N(V)||{}).name||'—')+' ↔ '+((N(Pr)||{}).name||'—');
 $('#msgs').innerHTML=MSGS.filter(m=>(m.f===V&&m.t===Pr)||(m.f===Pr&&m.t===V)).map(m=>{const dv=deliv(m);if(m.f!==V&&!dv)return'';
  return`<div class="b ${m.f===V?'o':''}" dir="auto">${esc(m.x)}<i>${m.tm} ${m.f===V?(dv?'✓✓':m.ok===0&&(m.j!==curJ||PL.idx>=PL.steps.length-1)?'⚠ not delivered':'✓'):''}</i></div>`}).join('');
 $('#msgs').scrollTop=1e6}
function encR(){const t=$('#msg').value||lastTxt;
 $('#enc').innerHTML='<table><tr><th>Char</th><th>Code point</th><th>Dec</th><th>UTF-8 hex</th><th>UTF-8 binary</th><th>ASCII</th></tr>'+Array.from(t).slice(0,80).map(ch=>{const cp=ch.codePointAt(0),b=new TextEncoder().encode(ch);return`<tr><td>${ch==='\n'?'⏎':esc(ch)}</td><td>U+${cp.toString(16).toUpperCase().padStart(4,'0')}</td><td>${cp}</td><td>${hx(b)}</td><td>${bn(b)}</td><td>${cp<128?cp:'—'}</td></tr>`}).join('')+'</table>'}
function inp(l,a,v,t){return`<label>${l}<input ${a} value="${esc(v)}" ${t||''}></label>`}
function cfgR(){const c=$('#cfg');
 if(!sel||(sel.k==='n'?!N(sel.id):!LK(sel.id))){c.innerHTML='<div class="m">Select a device or link</div>';return}
 if(sel.k==='l'){const l=LK(sel.id);c.innerHTML=`<h4>${esc(N(l.a).name)} ↔ ${esc(N(l.b).name)}</h4><label>Medium<select data-lf="m">${Object.entries(MED).map(([k,v])=>`<option value="${k}" ${k===l.m?'selected':''}>${v[0]}</option>`).join('')}</select></label>${inp('Delay (ms)','data-lf="d" type="number" step="any"',delay(l))}<button data-del="l">Disconnect</button>`;return}
 const n=N(sel.id),R=routes($('#mode').value);let h=`<h4 class="hd"><svg viewBox="0 0 24 24">${ICO[n.t]}</svg>${n.t==='pc'?'End device':n.t==='sw'?'Switch':n.t==='rt'?'Router':'Satellite'}</h4>${inp('Name','data-nf="name"',n.name)}<label>Region</label><div class="dd" id="ddR"></div><label>Connect to</label><div class="row" style="align-items:center;margin:0"><div class="dd" id="ddC"></div><button id="cbtn" type="button">Connect</button></div>`;
 if(n.t==='pc'||n.t==='rt')n.ifs.forEach((f,i)=>{const lk=S.links.find(l=>(l.a===n.id&&l.ai===i)||(l.b===n.id&&l.bi===i)),pe=lk?N(lk.a===n.id?lk.b:lk.a).name:'not connected';
  h+=`<div class="ly"><h4>eth${i} → ${esc(pe)}</h4>${inp('IP address'+(f.auto?' (auto)':''),`data-f="ip" data-i="${i}"`,f.ip)}${inp('Subnet mask',`data-f="mask" data-i="${i}"`,f.mask)}${inp('MAC address',`data-f="mac" data-i="${i}"`,f.mac)}</div>`});
 if(n.t==='pc')h+=inp('Default gateway'+(n.gwAuto?' (auto)':''),'data-nf="gw"',n.gw);
 if(n.t==='sw')h+='<h4>MAC address table</h4>'+rows(Object.entries(MT[n.id]||{}));
 if(n.t==='rt')h+='<h4>Routing table</h4>'+rows((R[n.id]||[]).map(e=>[n2ip(e.net)+'/'+e.m,(e.via?'via '+e.via:'connected')+' eth'+e.ifi+' metric '+e.met]));
 
 c.innerHTML=h+'<br><button data-del="n">Delete device</button>';initCfgDD(n)}
function fillSel(){const pcs=S.nodes.filter(n=>n.t==='pc');for(const id of['#src','#dst']){const e=$(id),v=e.value;e.innerHTML=pcs.map(n=>`<option value="${n.id}">${esc(n.name)}</option>`).join('');if(pcs.some(n=>n.id===v))e.value=v;else if(id==='#dst'&&pcs.length>1)e.value=pcs[pcs.length-1].id}}
function tab(t){document.querySelectorAll('#tabs button').forEach(b=>b.classList.toggle('act',b.dataset.t===t));['insp','cfg','enc','log'].forEach(x=>$('#'+x).hidden=x!==t)}
const stat=x=>$('#st').textContent=x;
function save(){try{localStorage.setItem('pjs2',JSON.stringify(S))}catch(e){}}
function touch(){autoAll();MT={};save();fillSel();draw();cfgR();chatR();barR()}
/* ---------- editing ---------- */
const okm=f=>f&&okip(f.ip)&&okip(f.mask),linked=(id,i)=>S.links.some(l=>(l.a===id&&l.ai===i)||(l.b===id&&l.bi===i));
const usedIps=ex=>S.nodes.flatMap(n=>n.ifs.filter(f=>f!==ex).map(f=>f.ip)).filter(Boolean);
function freeIp(b,m,st,ex){const u=usedIps(ex),sz=Math.pow(2,32-mlen(m))-2;for(let i=st;i<=sz;i++){const a=n2ip(b+i);if(!u.includes(a))return a}return''}
function newNet(p){const u=new Set(S.nodes.flatMap(x=>x.ifs.filter(okm).map(y=>net(y.ip,y.mask))));for(let k=p==='10'?0:1;;k++){const b=ip2n(p==='10'?'10.0.'+k+'.0':'192.168.'+k+'.0');if(!u.has(b))return b}}
function autoNode(n){if(n.t!=='pc'&&n.t!=='rt')return;
 n.ifs.forEach((f,i)=>{if((f.ip&&!f.auto)||(n.t==='rt'&&!linked(n.id,i)))return;
  const ps=peers(n.id,i,'x').map(p=>({n:N(p.n),f:N(p.n).ifs[p.i]})),hp=ps.find(x=>x.n.t==='pc'&&okm(x.f)),rp=ps.find(x=>x.n.t==='rt'&&okm(x.f));let T=null;
  if(n.t==='pc'){
   if(rp)T={b:net(rp.f.ip,rp.f.mask),m:rp.f.mask,gw:rp.f.ip,st:10};
   else if(hp)T={b:net(hp.f.ip,hp.f.mask),m:hp.f.mask,gw:hp.n.gw,st:10};
   else{const g=S.nodes.find(x=>x!==n&&x.t==='pc'&&x.rg&&x.rg===n.rg&&okm(x.ifs[0]));
    if(g)T={b:net(g.ifs[0].ip,g.ifs[0].mask),m:g.ifs[0].mask,gw:g.gw,st:10};
    else if(ps.length&&!ps.some(x=>x.n.t==='rt'))T={b:newNet('192'),m:'255.255.255.0',gw:'',st:10}}
  }else{
   if(hp)T={b:net(hp.f.ip,hp.f.mask),m:hp.f.mask,st:1};
   else if(rp)T={b:net(rp.f.ip,rp.f.mask),m:rp.f.mask,st:1};
   else{const r2=ps.find(x=>x.n.t==='rt');
    if(r2&&!okip(r2.f.ip)){const b=newNet('10');f.mask=r2.f.mask='255.255.255.252';f.ip=n2ip(b+1);r2.f.ip=n2ip(b+2);f.auto=r2.f.auto=1;return}
    if(ps.some(x=>x.n.t==='pc'))T={b:newNet('192'),m:'255.255.255.0',st:1}}}
  if(!T)return;
  if(!(okip(f.ip)&&net(f.ip,T.m)===T.b&&!usedIps(f).includes(f.ip))){f.mask=T.m;f.ip=freeIp(T.b,T.m,T.st,f)}
  f.auto=1;if(n.t==='pc'&&T.gw&&(!n.gw||n.gwAuto)){n.gw=T.gw;n.gwAuto=1}})}
function autoAll(){for(let k=0;k<3;k++)S.nodes.forEach(autoNode)}
const B={type:'pc',rg:'Region 1',to:'',cab:''},CB={to:''};
const TYPES=[{v:'pc',t:'PC'},{v:'sw',t:'Switch'},{v:'rt',t:'Router'}],CAB=[{v:'',t:'Auto'},{v:'cu',t:'Copper'},{v:'fb',t:'Fiber'},{v:'wf',t:'Wi-Fi'}];
const regions=()=>[...new Set([...(S.regions||[]),...S.nodes.map(n=>n.rg).filter(Boolean)])];
const addRegion=v=>{S.regions=S.regions||[];if(!regions().includes(v))S.regions.push(v)};
const rOpts=()=>regions().map(r=>({v:r,t:r}));
const tOpts=rg=>[{v:'',t:'Not connected'},...S.nodes.filter(n=>n.rg===rg||n.t==='rt').map(n=>({v:n.id,t:n.name+(n.rg!==rg?' ('+n.rg+')':'')}))];
function dd(id,get,val,fn,foot){const el=document.getElementById(id);if(!el)return;const o=get(),cur=o.find(x=>x.v===val)||o[0]||{v:'',t:'-'};el.dataset.v=cur.v;
 el.innerHTML=`<button class="ddb" type="button">${esc(cur.t)}</button><div class="ddm">${o.map(x=>`<button type="button" class="ddo ${x.v===cur.v?'on':''}" data-v="${esc(x.v)}">${esc(x.t)}</button>`).join('')}${foot?'<div class="ddn"><input placeholder="New region name" maxlength="24"><button type="button" class="ddadd">Add</button></div>':''}</div>`;
 const done=(v,nw)=>{el.classList.remove('open');fn(v,nw);if(document.getElementById(id)===el)dd(id,get,v,fn,foot)};
 el.onclick=e=>{const t=e.target;if(t.classList.contains('ddb')){document.querySelectorAll('.dd.open').forEach(x=>x!==el&&x.classList.remove('open'));el.classList.toggle('open');const mm=el.querySelector('.ddm');mm.classList.remove('r');if(mm.getBoundingClientRect().right>document.documentElement.clientWidth-6)mm.classList.add('r')}else if(t.classList.contains('ddo'))done(t.dataset.v,0);else if(t.classList.contains('ddadd')){const v=el.querySelector('.ddn input').value.trim();if(v)done(v,1)}};
 el.onkeydown=e=>{if(e.key==='Enter'&&e.target.tagName==='INPUT')el.querySelector('.ddadd').click()}}
document.addEventListener('click',e=>{if(!e.target.closest('.dd'))document.querySelectorAll('.dd.open').forEach(x=>x.classList.remove('open'))});
function barR(){if(!regions().includes(B.rg))B.rg=regions()[0]||'Region 1';if(!tOpts(B.rg).some(o=>o.v===B.to))B.to='';
 dd('ddType',()=>TYPES,B.type,v=>{B.type=v});
 dd('ddReg',rOpts,B.rg,(v,nw)=>{if(nw)addRegion(v);B.rg=v;B.to='';barR()},1);
 dd('ddTo',()=>tOpts(B.rg),B.to,v=>{B.to=v});
 dd('ddCab',()=>CAB,B.cab,v=>{B.cab=v})}
function spot(rg,ex){const ns=S.nodes.filter(n=>n!==ex),m=ns.filter(n=>n.rg===rg),far=(x,y)=>Math.min(999,...ns.map(n=>Math.hypot(n.x-x,n.y-y)));let b={x:500,y:270},bd=-1;
 if(m.length){const cx=m.reduce((a,n)=>a+n.x,0)/m.length,cy=m.reduce((a,n)=>a+n.y,0)/m.length;
  for(let r=0;r<=360;r+=40)for(let a=0;a<360;a+=30){const x=Math.round(cx+r*Math.cos(a*Math.PI/180)),y=Math.round(cy+r*Math.sin(a*Math.PI/180));if(x<40||x>960||y<40||y>500)continue;const d=far(x,y);if(d>=85)return{x,y};if(d>bd){bd=d;b={x,y}}}return b}
 for(let x=60;x<=940;x+=60)for(let y=60;y<=500;y+=60){const d=far(x,y);if(d>bd){bd=d;b={x,y}}}return b}
function newName(t){if(t==='pc'){for(let i=0;i<26;i++){const nm='Device '+String.fromCharCode(65+i);if(!S.nodes.some(n=>n.name===nm))return nm}return'Device '+(S.nodes.length+1)}const L=t==='sw'?'Switch':'Router';let k=1;while(S.nodes.some(n=>n.name===L+' '+k))k++;return L+' '+k}
function addDevice(){const sp=spot(B.rg),n=addNode(B.type,newName(B.type),B.rg,sp.x,sp.y);let err='';
 if(B.to)err=connect(n.id,B.to,B.cab);sel={k:'n',id:n.id};touch();tab('cfg');const f=n.ifs[0];
 stat(err||n.name+' added to '+B.rg+(f&&f.ip?' with IP '+f.ip:''));B.to='';barR()}
function initCfgDD(n){dd('ddR',rOpts,n.rg,(v,nw)=>{if(nw)addRegion(v);if(v===n.rg)return;n.rg=v;const sp=spot(v,n);n.x=sp.x;n.y=sp.y;touch()},1);
 const to=()=>[{v:'',t:'Choose device'},...S.nodes.filter(x=>x!==n&&!S.links.some(l=>(l.a===n.id&&l.b===x.id)||(l.a===x.id&&l.b===n.id))).map(x=>({v:x.id,t:x.name+' ('+x.rg+')'}))];
 CB.to='';dd('ddC',to,'',v=>{CB.to=v})}
function addNode(t,name,rg,x,y,ip,gw){const n={id:'n'+S.seq++,t,name,rg,x,y,ifs:[],gw:gw||'',gwAuto:t==='pc'&&!gw};if(t==='pc')n.ifs.push({ip:ip||'',mask:'255.255.255.0',mac:mac(),auto:!ip});S.nodes.push(n);return n}
const lnk=(a,ai,b,bi,m)=>S.links.push({id:'l'+S.seq++,a:a.id,ai,b:b.id,bi,m,d:null});
function connect(a,b,med){const A=N(a),B=N(b);if(a===b||S.links.some(l=>(l.a===a&&l.b===b)||(l.a===b&&l.b===a)))return'Devices already linked';
 const used=(n,j)=>S.links.some(l=>(l.a===n.id&&l.ai===j)||(l.b===n.id&&l.bi===j));
 if((A.t==='pc'&&used(A,0))||(B.t==='pc'&&used(B,0)))return'A PC has only one interface';
 const ifi=n=>{if(n.t==='sw'||n.t==='sat')return 0;let i=n.ifs.findIndex((f,j)=>!used(n,j));if(i<0){n.ifs.push({ip:'',mask:'255.255.255.0',mac:mac(),auto:1});i=n.ifs.length-1}return i};
 lnk(A,ifi(A),B,ifi(B),A.t==='sat'||B.t==='sat'?'sat':(med||(A.t==='rt'&&B.t==='rt'?'fb':'cu')));touch();return''}
function def(){S.nodes=[];S.links=[];S.seq=1;S.mc=1;S.cfg={satMs:120};S.regions=['Region 1','Region 2'];
 const A=addNode('pc','Device A','Region 1',80,110,'192.168.1.10','192.168.1.1'),B=addNode('pc','Device B','Region 1',80,340,'192.168.1.11','192.168.1.1'),
 S1=addNode('sw','Switch 1','Region 1',230,225),R1=addNode('rt','Router 1','Region 1',390,225),R2=addNode('rt','Router 2','Region 2',610,225),
 S2=addNode('sw','Switch 2','Region 2',770,225),C=addNode('pc','Device C','Region 2',920,110,'192.168.2.10','192.168.2.1'),D=addNode('pc','Device D','Region 2',920,340,'192.168.2.11','192.168.2.1');
 const ri=(a,b)=>[{ip:a,mask:'255.255.255.0',mac:mac()},{ip:b,mask:'255.255.255.252',mac:mac()}];
 R1.ifs=ri('192.168.1.1','10.0.0.1');R2.ifs=ri('192.168.2.1','10.0.0.2');
 lnk(A,0,S1,0,'cu');lnk(B,0,S1,0,'cu');lnk(S1,0,R1,0,'cu');lnk(R1,1,R2,1,'fb');lnk(R2,0,S2,0,'cu');lnk(S2,0,C,0,'cu');lnk(S2,0,D,0,'cu')}
function load(){try{const j=JSON.parse(localStorage.getItem('pjs2'));if(j&&j.nodes){Object.assign(S,j);return 1}}catch(e){}return 0}
/* ---------- playback ---------- */
const tok=(x,y,v)=>{const e=$('#tok');e.setAttribute('cx',x);e.setAttribute('cy',y);e.style.display=v?'block':'none'};
async function go(i,an,my){const s=PL.steps[i],tg=s&&N(s.lost?s.to:s.node);if(!tg)return;
 if(an&&s.from){const a=N(s.from),d=900/PL.spd;await new Promise(r=>{const t0=performance.now(),f=t=>{if(my!==PL.run){r();return}const k=Math.min(1,(t-t0)/d),kk=s.lost?k*.55:k;tok(a.x+(tg.x-a.x)*kk,a.y+(tg.y-a.y)*kk,1);k<1?requestAnimationFrame(f):r()};requestAnimationFrame(f)});if(my!==PL.run)return}
 PL.idx=i;const n=N(s.node);s.lost?tok(0,0,0):tok(n.x,n.y,1);show();stat(s.title)}
function ctlR(){const e=PL.idx>=0&&PL.idx<PL.steps.length-1;$('#pp').textContent=PL.playing?'Pause':e?'Resume':'Play'}
async function play(){if(PL.playing||!PL.steps.length)return;if(PL.idx>=PL.steps.length-1)PL.idx=-1;const my=++PL.run;PL.playing=true;ctlR();
 while(my===PL.run&&PL.idx<PL.steps.length-1){await go(PL.idx+1,1,my);if(my!==PL.run)return;await new Promise(r=>setTimeout(r,450/PL.spd))}
 if(my===PL.run){PL.playing=false;ctlR()}}
const pause=()=>{PL.run++;PL.playing=false;ctlR()};
function send(){pause();const o={src:$('#src').value,dst:$('#dst').value,text:$('#msg').value,proto:$('#proto').value,mode:$('#mode').value,mss:+$('#mss').value,loss:$('#loss').checked,dns:$('#dns').checked};
 if(!o.text.trim()){stat('Enter a message');return}if(!o.src||!o.dst||o.src===o.dst){stat('Select two different devices');return}
 const nb=new TextEncoder().encode(o.text).length;if(nb>20000){stat('Message too long (max 20000 bytes)');return}if(o.proto==='tcp'&&Math.ceil(nb/Math.max(4,o.mss|0||1460))>40){stat('Too many segments (max 40). Increase Max data per segment.');return}
 S.cfg.satMs=+$('#satms').value||120;lastTxt=o.text;const r=plan(o);PL.steps=r.st;PL.idx=-1;curJ=++JID;
 MSGS.push({f:o.src,t:o.dst,x:o.text,j:curJ,ok:r.ok,di:r.st.findIndex(s=>s.deliver),tm:new Date().toTimeString().slice(0,5)});
 $('#msg').value='';tlR();tok(0,0,0);show();encR();play()}
/* ---------- events ---------- */
const svg=$('#svg'),pt=e=>{const p=svg.createSVGPoint();p.x=e.clientX;p.y=e.clientY;return p.matrixTransform(svg.getScreenCTM().inverse())};
svg.addEventListener('pointerdown',e=>{const nd=e.target.closest('[data-n]'),lk=e.target.closest('[data-l]');
 if(nd){drag={id:nd.dataset.n,mv:0};svg.setPointerCapture(e.pointerId)}else if(lk){sel={k:'l',id:lk.dataset.l};draw();cfgR();tab('cfg')}else{sel=null;draw();cfgR()}});
svg.addEventListener('pointermove',e=>{if(!drag)return;const p=pt(e),n=N(drag.id);drag.mv=1;n.x=Math.round(Math.max(30,Math.min(970,p.x)));n.y=Math.round(Math.max(30,Math.min(500,p.y)));draw()});
svg.addEventListener('pointerup',()=>{if(!drag)return;const d=drag;drag=null;
 if(d.mv){touch();return}
 if(lkOn){if(!lkFrom)lkFrom=d.id;else{const r=connect(lkFrom,d.id,B.cab);lkFrom=null;if(r)stat(r)}}else{sel={k:'n',id:d.id};tab('cfg')}draw();cfgR()});
$('#addbtn').onclick=addDevice;
$('#lkb').onclick=()=>{lkOn=!lkOn;lkFrom=null;$('#lkb').textContent='Link mode: '+(lkOn?'on':'off');$('#lkb').classList.toggle('act',lkOn);draw()};
$('#bsave').onclick=()=>{save();stat('Topology saved')};$('#bload').onclick=()=>{if(load()){touch();stat('Topology loaded')}else stat('Nothing saved')};
$('#brs').onclick=()=>{def();sel=null;PL.steps=[];PL.idx=-1;MSGS=[];tlR();tok(0,0,0);touch();show()};
$('#cfg').addEventListener('change',e=>{const d=e.target.dataset,v=e.target.value.trim();if(!d.nf&&!d.f&&!d.lf)return;
 if(d.nf){N(sel.id)[d.nf]=v;if(d.nf==='gw')N(sel.id).gwAuto=(v==='')}else if(d.f){const f=N(sel.id).ifs[+d.i];f[d.f]=v;f.auto=(d.f==='ip'&&v==='')}else if(d.lf){const l=LK(sel.id);if(d.lf==='d')l.d=+v;else{l.m=v;l.d=null}}touch()});
$('#cfg').addEventListener('click',e=>{if(e.target.id==='cbtn'){if(CB.to){const r=connect(sel.id,CB.to,B.cab);CB.to='';if(r)stat(r)}return}const d=e.target.dataset.del;if(!d)return;
 if(d==='l')S.links=S.links.filter(l=>l.id!==sel.id);else{S.links=S.links.filter(l=>l.a!==sel.id&&l.b!==sel.id);S.nodes=S.nodes.filter(n=>n.id!==sel.id)}sel=null;touch();clearJourney()});
$('#tabs').onclick=e=>{if(e.target.dataset.t)tab(e.target.dataset.t)};
$('#tl').onclick=e=>{const i=e.target.dataset.i;if(i==null)return;pause();go(+i,0,PL.run)};
$('#pp').onclick=()=>PL.playing?pause():play();
$('#nx').onclick=()=>{pause();if(PL.idx<PL.steps.length-1)go(PL.idx+1,0,PL.run)};
$('#pv').onclick=()=>{pause();if(PL.idx>0)go(PL.idx-1,0,PL.run);else{PL.idx=-1;tok(0,0,0);show()}};
$('#rst').onclick=()=>{pause();PL.idx=-1;tok(0,0,0);show();ctlR()};

$('#send').onclick=send;$('#msg').oninput=encR;
$('#v1').onclick=()=>{vw='src';$('#v1').classList.add('act');$('#v2').classList.remove('act');chatR()};
$('#v2').onclick=()=>{vw='dst';$('#v2').classList.add('act');$('#v1').classList.remove('act');chatR()};
['#src','#dst','#mode'].forEach(s=>$(s).onchange=()=>{chatR();cfgR()});
if(!load())def();$('#satms').value=S.cfg.satMs;fillSel();touch();show();encR();
