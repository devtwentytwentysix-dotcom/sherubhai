/* Sheru City Drive: an original fan game for this site. Own engine, own models, WebGL2. */
(function () {
'use strict';
var HERE = document.currentScript && document.currentScript.src;
var root, cv, gl, ui = {}, running = false, paused = false;
var M = Math, PI = M.PI, sin = M.sin, cos = M.cos, abs = M.abs, min = M.min, max = M.max, hyp = M.hypot;
var seed = 7; function rnd() { seed = (seed * 16807) % 2147483647; return (seed - 1) / 2147483646; }
function clamp(v, a, b) { return v < a ? a : v > b ? b : v; }
function wrap(a) { while (a > PI) a -= 2 * PI; while (a < -PI) a += 2 * PI; return a; }
function pick(a) { return a[M.floor(M.random() * a.length)]; }

/* ---------- matrices (column major) ---------- */
function mul(a, b) { var o = new Float32Array(16); for (var c = 0; c < 4; c++) for (var r = 0; r < 4; r++) o[c * 4 + r] = a[r] * b[c * 4] + a[4 + r] * b[c * 4 + 1] + a[8 + r] * b[c * 4 + 2] + a[12 + r] * b[c * 4 + 3]; return o; }
function persp(f, a, n, r) { var t = 1 / M.tan(f / 2); return new Float32Array([t / a, 0, 0, 0, 0, t, 0, 0, 0, 0, (r + n) / (n - r), -1, 0, 0, 2 * r * n / (n - r), 0]); }
function ortho(s, n, f) { return new Float32Array([1 / s, 0, 0, 0, 0, 1 / s, 0, 0, 0, 0, -2 / (f - n), 0, 0, 0, -(f + n) / (f - n), 1]); }
function look(e, t) {
	var z = [e[0] - t[0], e[1] - t[1], e[2] - t[2]], l = hyp(z[0], z[1], z[2]); z = z.map(function (v) { return v / l; });
	var x = [z[2], 0, -z[0]]; l = hyp(x[0], x[2]); x = [x[0] / l, 0, x[2] / l];
	var y = [z[1] * x[2] - z[2] * x[1], z[2] * x[0] - z[0] * x[2], z[0] * x[1] - z[1] * x[0]];
	return new Float32Array([x[0], y[0], z[0], 0, x[1], y[1], z[1], 0, x[2], y[2], z[2], 0, -(x[0] * e[0] + x[1] * e[1] + x[2] * e[2]), -(y[0] * e[0] + y[1] * e[1] + y[2] * e[2]), -(z[0] * e[0] + z[1] * e[1] + z[2] * e[2]), 1]);
}
function TR(x, y, z, ry, s) { s = s || 1; var c = cos(ry || 0) * s, n = sin(ry || 0) * s; return new Float32Array([c, 0, -n, 0, 0, s, 0, 0, n, 0, c, 0, x, y, z, 1]); }
function RX(a) { var c = cos(a), s = sin(a); return new Float32Array([1, 0, 0, 0, 0, c, s, 0, 0, -s, c, 0, 0, 0, 0, 1]); }
function RZ(a) { var c = cos(a), s = sin(a); return new Float32Array([c, s, 0, 0, -s, c, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]); }

/* ---------- mesh builder ---------- */
var WIN = 1, GLOW = 2, SKY = 3, SEA = 4, GLOSS = 5;
function hex(h) { return [parseInt(h.slice(1, 3), 16), parseInt(h.slice(3, 5), 16), parseInt(h.slice(5, 7), 16)]; }
var SURF = { '#4a4e5c': 13, '#69ad5c': 14, '#6fb562': 14, '#59a85a': 14, '#5cab5a': 14, '#4ca654': 14, '#c8cad3': 15, '#b7bac6': 15, '#c2b89f': 15, '#aab0bf': 15, '#cfd3de': 15, '#b9bfce': 15, '#e4d8bf': 18, '#ecd9a6': 19, '#b5482c': 20, '#8a3a2a': 20, '#a8622e': 20, '#40506e': 20, '#f5ecd9': 16, '#efe3cb': 16, '#fffaf0': 18, '#ece5d4': 18, '#d9b38c': 16, '#c9d3e2': 16, '#e6d7b8': 16, '#b9c7d6': 16, '#d99a7c': 16, '#a9b7a0': 16, '#e3c1a4': 16, '#8fa3bd': 16, '#e2b12f': 10, '#ffc425': 0 };
function Mesh() { this.p = []; this.n = []; this.c = []; this.ox = 0; this.oz = 0; }
Mesh.prototype = {
	v: function (p, n, c, m) { this.p.push(p[0] + this.ox, p[1], p[2] + this.oz); this.n.push(n[0], n[1], n[2]); this.c.push(c[0], c[1], c[2], m || 0); },
	tri: function (a, b, c, n, col, m) { this.v(a, n, col, m); this.v(b, n, col, m); this.v(c, n, col, m); },
	quad: function (a, b, c, d, n, col, m) { this.tri(a, b, c, n, col, m); this.tri(a, c, d, n, col, m); },
	/* centre x,z; y is the bottom */
	box: function (x, y, z, w, h, d, col, m, top) {
		if (col === '#e2b12f' || col === '#e8c04c') m = 10; m = m || SURF[col]; col = hex(col); top = top ? hex(top) : col; w /= 2; d /= 2; var a = x - w, b = x + w, e = z - d, f = z + d, t = y + h;
		this.quad([a, y, f], [b, y, f], [b, t, f], [a, t, f], [0, 0, 1], col, m); this.quad([b, y, e], [a, y, e], [a, t, e], [b, t, e], [0, 0, -1], col, m);
		this.quad([b, y, f], [b, y, e], [b, t, e], [b, t, f], [1, 0, 0], col, m); this.quad([a, y, e], [a, y, f], [a, t, f], [a, t, e], [-1, 0, 0], col, m);
		this.quad([a, t, f], [b, t, f], [b, t, e], [a, t, e], [0, 1, 0], top, m === WIN || m === 21 ? 15 : m); return this;
	},
	flat: function (x, y, z, w, d, col, m) { m = m || SURF[col]; w /= 2; d /= 2; this.quad([x - w, y, z + d], [x + w, y, z + d], [x + w, y, z - d], [x - w, y, z - d], [0, 1, 0], hex(col), m); return this; },
	ball: function (x, y, z, rx, ry, rz, col, m, s) {
		s = s || 8; if (col === '#e2b12f' || col === '#f7da80') m = 10; col = hex(col); var k = M.ceil(s / 2) + 1, self = this;
		function pt(i, j) { var t = i / k * PI, f = j / s * 2 * PI, n = [sin(t) * cos(f), cos(t), sin(t) * sin(f)]; return [[x + n[0] * rx, y + n[1] * ry, z + n[2] * rz], n]; }
		for (var i = 0; i < k; i++) for (var j = 0; j < s; j++) { var a = pt(i, j), b = pt(i + 1, j), c = pt(i + 1, j + 1), d = pt(i, j + 1); [a, b, c, a, c, d].forEach(function (q) { self.v(q[0], q[1], col, m); }); } return this;
	},
	/* upright tapered cylinder; y is the bottom */
	cyl: function (x, y, z, r0, r1, h, col, m, s) {
		s = s || 10; m = col === '#e8c04c' ? 10 : m || SURF[col]; col = hex(col);
		for (var i = 0; i < s; i++) { var a = i / s * 2 * PI, b = (i + 1) / s * 2 * PI, A = [cos(a), sin(a)], B = [cos(b), sin(b)], n = [cos((a + b) / 2), 0, sin((a + b) / 2)];
			this.quad([x + A[0] * r0, y, z + A[1] * r0], [x + B[0] * r0, y, z + B[1] * r0], [x + B[0] * r1, y + h, z + B[1] * r1], [x + A[0] * r1, y + h, z + A[1] * r1], n, col, m);
			this.tri([x, y + h, z], [x + A[0] * r1, y + h, z + A[1] * r1], [x + B[0] * r1, y + h, z + B[1] * r1], [0, 1, 0], col, m); } return this;
	},
	/* wheel lying along x */
	wheel: function (x, y, z, r, w, rim) {
		var s = 14, k = hex('#17181d'), q = hex(rim || '#c9ccd6'); w /= 2;
		for (var i = 0; i < s; i++) { var a = i / s * 2 * PI, b = (i + 1) / s * 2 * PI, A = [cos(a) * r, sin(a) * r], B = [cos(b) * r, sin(b) * r];
			this.quad([x - w, y + A[0], z + A[1]], [x + w, y + A[0], z + A[1]], [x + w, y + B[0], z + B[1]], [x - w, y + B[0], z + B[1]], [0, cos((a + b) / 2), sin((a + b) / 2)], k);
			for (var e = -1; e < 2; e += 2) { this.tri([x + e * w, y, z], [x + e * w, y + A[0], z + A[1]], [x + e * w, y + B[0], z + B[1]], [e, 0, 0], k); if (i % 2) this.tri([x + e * (w + .01), y, z], [x + e * (w + .01), y + A[0] * .68, z + A[1] * .68], [x + e * (w + .01), y + B[0] * .68, z + B[1] * .68], [e, 0, 0], q, GLOSS); } } return this;
	},
	/* car body: list of [z, y, halfWidth] rings, bottom to top on the sides */
	shell: function (pr, y0, col, m) {
		col = hex(col); var self = this;
		for (var i = 0; i < pr.length - 1; i++) { var a = pr[i], b = pr[i + 1], dz = b[0] - a[0], dy = b[1] - a[1], l = hyp(dz, dy) || 1, n = [0, dz / l, -dy / l]; if (n[1] < 0) n = [0, -n[1], -n[2]];
			self.quad([-a[2], a[1], a[0]], [a[2], a[1], a[0]], [b[2], b[1], b[0]], [-b[2], b[1], b[0]], n, col, m);
			[-1, 1].forEach(function (e) { self.quad([e * a[3], y0, a[0]], [e * b[3], y0, b[0]], [e * b[2], b[1], b[0]], [e * a[2], a[1], a[0]], [e * .95, .3, 0], col, m); }); }
		var f = pr[0], g = pr[pr.length - 1];
		self.quad([-f[3], y0, f[0]], [f[3], y0, f[0]], [f[2], f[1], f[0]], [-f[2], f[1], f[0]], [0, 0, -1], col, m); self.quad([-g[3], y0, g[0]], [g[3], y0, g[0]], [g[2], g[1], g[0]], [-g[2], g[1], g[0]], [0, 0, 1], col, m); return this;
	},
	done: function () {
		var va = gl.createVertexArray(); gl.bindVertexArray(va);
		[[0, new Float32Array(this.p), 3, gl.FLOAT, false], [1, new Float32Array(this.n), 3, gl.FLOAT, false], [2, new Uint8Array(this.c), 4, gl.UNSIGNED_BYTE, false]].forEach(function (a) { gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, a[1], gl.STATIC_DRAW); gl.enableVertexAttribArray(a[0]); gl.vertexAttribPointer(a[0], a[2], a[3], a[4], 0, 0); });
		return { va: va, n: this.p.length / 3 };
	}
};

/* ---------- shaders ---------- */
var SKIN = 'layout(location=3) in vec4 b;uniform mat4 B[19];uniform float K,Q;', SKM = 'mat4 M=W;if(K>.5){float k=b.z/255.;M=W*(B[int(b.x+.5)]*k+B[int(b.y+.5)]*(1.-k));}';
var VS = '#version 300 es\nlayout(location=0) in vec3 p;layout(location=1) in vec3 n;layout(location=2) in vec4 c;' + SKIN + 'uniform mat4 V,W,S;out vec3 wp,wn,col,lp,ln;flat out int mt;out float pw;out vec4 sp;void main(){' + SKM + 'vec4 w=M*vec4(p*Q,1.);lp=p*Q;wp=w.xyz;pw=K>.5?b.w/255.:0.;ln=n;wn=mat3(M)*n;col=pow(c.rgb/255.,vec3(2.2));mt=int(c.a+.5);sp=S*w;gl_Position=V*w;}';
var FS = `#version 300 es
precision highp float;precision highp sampler2DShadow;
in vec3 wp,wn,col,lp,ln;flat in int mt;in float pw;in vec4 sp;uniform sampler2D J;
uniform vec3 L,E,F,T1,T2,T3;uniform vec4 HL;uniform float N,T,A,G,H;uniform sampler2DShadow D;out vec4 o;
float h(vec2 q){return fract(sin(dot(q,vec2(12.98,78.23)))*43758.5);}
float ns(vec2 q){vec2 i=floor(q),f=fract(q);f=f*f*(3.-2.*f);return mix(mix(h(i),h(i+vec2(1,0)),f.x),mix(h(i+vec2(0,1)),h(i+vec2(1,1)),f.x),f.y);}
float fb(vec2 q){return ns(q)*.5+ns(q*2.1+7.)*.27+ns(q*4.3+3.)*.15+ns(q*8.7)*.08;}
vec3 sky(vec3 d){float y=max(d.y,0.);vec3 c=mix(vec3(.60,.74,.88),vec3(.085,.25,.60),pow(y,.5));c+=vec3(1.,.72,.4)*pow(max(dot(d,L),0.),24.)*.28;return mix(c,mix(vec3(.030,.040,.085),vec3(.004,.007,.022),pow(y,.5)),N);}
vec3 clouds(vec3 d,vec3 c){if(d.y<.02)return c;vec2 q=d.xz/(d.y+.16)*1.25+T*.004;float k=fb(q),m=smoothstep(.50,.76,k)*smoothstep(.02,.20,d.y);float s=smoothstep(.0,.22,fb(q+L.xz*.13)-k+.10);return mix(c,mix(mix(vec3(1.),vec3(.62,.68,.78),s),vec3(.03,.036,.06),N),m*.92);}
vec3 env(vec3 r){vec3 c=sky(vec3(r.x,abs(r.y),r.z));if(r.y<0.)return mix(vec3(.20,.20,.21),vec3(.012,.013,.02),N);float a=atan(r.x,r.z)*9.,b=.05+.17*h(vec2(floor(a),3.));float k=smoothstep(b+.012,b-.012,r.y);vec3 w=mix(vec3(.30,.29,.29),vec3(.03,.03,.05),N)*(.7+.6*h(vec2(floor(a),9.)));return mix(c,w,k);}
vec3 aces(vec3 x){return clamp(x*(2.51*x+.03)/(x*(2.43*x+.59)+.14),0.,1.);}
void main(){vec3 c=col,n=normalize(wn),dv=wp-E;float dist=length(dv);vec3 v=-dv/dist;
if(mt==3){vec3 k=clouds(-v,sky(-v));k+=vec3(1.,.9,.7)*smoothstep(.9993,.9997,dot(-v,L))*8.*(1.-N);if(N>.5)k+=step(.9975,h(floor(v.xy*190.+v.z*70.)))*step(.1,-v.y)*.5;o=vec4(pow(aces(k*.80),vec3(1./2.2)),1.);return;}
if(dot(n,v)<0.&&(mt==12||mt==17||mt==26))n=-n;
if(pw>.004||mt==23){float X=lp.x/.00197,Y=1051.-lp.y/.00197,sd=0.;vec2 q,q2;if(mt==23)q=vec2(1088.-abs(X),Y+262.);else if(mt==24)q=vec2(1056.+X,Y+111.);else if(mt==26)q=vec2(1060.+clamp(X,-30.,30.),clamp(Y-552.,1.,339.));
else{float v=mt==25?clamp(Y,226.,596.)+831.:mt==12&&Y>200.?clamp(Y,201.,299.)+1228.:clamp(Y,1.,1055.);vec3 a=abs(ln);sd=smoothstep(.46,.66,a.x/(a.x+a.z+1e-4));q=vec2((ln.z<0.?510.:170.)+clamp(X,-168.,168.),v);q2=vec2(850.+clamp(lp.z/.00197,-168.,168.),v);}
const vec2 R=vec2(1100.,1528.);vec3 gx=dFdx(lp)/.00197,gy=dFdy(lp)/.00197;vec3 k=textureGrad(J,q/R,gx.xy/R,gy.xy/R).rgb;if(sd>0.)k=mix(k,textureGrad(J,q2/R,gx.zy/R,gy.zy/R).rgb,sd);k=pow(k,vec3(2.2));if(mt!=23&&mt!=24)k*=col;c=mix(c,k,pw);}
float em=0.,gl=0.,sp0=.04,met=0.,ref=0.,soft=0.,near=1.-smoothstep(25.,110.,dist);vec2 u=abs(n.y)>.6?wp.xz:vec2(abs(n.x)>.5?wp.z:wp.x,wp.y);
if(mt==6){c*=T1;gl=70.;ref=1.;sp0=.05;met=.42;c*=1.+.05*(h(floor(lp.xy*420.)+floor(lp.z*420.))-.5)*near;}
else if(mt==7){c*=T1;soft=.35;c*=.93+.14*fb(lp.xy*22.+lp.z*9.);}
else if(mt==8){c*=T2;soft=.3;c*=.90+.2*fb(vec2(lp.x+lp.z,lp.y)*vec2(90.,24.));}
else if(mt==9){c*=T3;soft=.45;gl=14.;sp0=.02;}
else if(mt==10){met=1.;gl=60.;ref=1.;}
else if(mt==5){gl=120.;ref=1.;}
else if(mt==11||mt==25){soft=mix(.12,.35,pw);c*=mix(.74,.66,pw);float wv=sin((lp.x+lp.z)*900.)*sin(lp.y*900.);c*=.975+.02*wv*(1.-smoothstep(2.,8.,dist))+.03*fb(lp.xy*14.);}
else if(mt==12||mt==26){soft=.40;c*=mix(.70+.28*ns(vec2(lp.x*260.+lp.z*120.,lp.y*46.)),.84,pw);}
else if(mt==23){gl=220.;ref=.55;sp0=.05;}
else if(mt==24){gl=30.;sp0=.06;soft=.3;c*=.62;}
else if(mt==17){soft=.6;c*=.75+.5*ns(wp.xz*5.+wp.y*4.);}
else if(mt==1||mt==16){float id=h(floor(wp.xz/60.+.5));float dirt=fb(u*.35)*.22+fb(u*2.7)*.10;c*=.88+dirt-.20*exp(-wp.y*.55);
 if(mt==1){vec2 q=vec2(u.x/3.,(wp.y-.2)/3.4),f=fract(q),i=floor(q);if(id>.45&&near>0.){vec2 b=vec2(u.x*4.2,wp.y*11.);b.x+=.5*mod(floor(b.y),2.);vec2 e=abs(fract(b)-.5);float m=smoothstep(.40,.47,max(e.x,e.y*1.0));c*=mix(1.,mix(.86+.24*h(floor(b)),1.22,m*.7),near);}
  vec2 e=abs(f-vec2(.5,.55))-vec2(.30,.27);float b=max(e.x,e.y);if(f.y>.225&&f.y<.275&&abs(f.x-.5)<.35)c=mix(c,vec3(.62),.75);if(f.y<.045)c*=.72;
  if(b<0.){float r=h(i+floor(wp.xz/60.));if(b>-.035||abs(f.x-.5)<.012||abs(f.y-.68)<.01){c=vec3(.55,.56,.57)*(id>.7?.18:1.);}else{float cur=step(.55,r)*step(abs(abs(f.x-.5)-.24),.05+.05*r);c=mix(vec3(.018,.024,.032),vec3(.42,.39,.34)*.55,cur);c*=.55+.9*smoothstep(-.02,-.10,b);ref=1.3;gl=140.;n=normalize(n+vec3(h(i)-.5,h(i+3.)-.5,h(i+5.)-.5)*.045);if(N>.5&&r>.45){c=vec3(1.,.62,.24)*(.55+.45*r)*(cur>.5?.55:1.);em=1.;}}}
  else if(b<.05)c*=.80;}}
else if(mt==13){float k=fb(wp.xz*.35);c=vec3(.060,.061,.066)*(.72+.62*k)*(1.+.55*(ns(wp.xz*46.)-.5)*near);float cr=abs(fb(wp.xz*.55+11.)-.47);c*=mix(1.,.62,smoothstep(.006,.0,cr)*near*.8);gl=18.;sp0=.02;}
else if(mt==14){float k=fb(wp.xz*.22),g=ns(wp.xz*vec2(9.,7.)),b=ns(wp.xz*vec2(38.,31.));c=mix(vec3(.050,.120,.022),vec3(.135,.200,.045),k)*(.62+.42*g+.5*(b-.2)*near);n=normalize(n+vec3(g-.5,0.,b-.5)*.5*near);soft=.3;}
else if(mt==15){vec2 q=wp.xz*.9,f=abs(fract(q)-.5);float m=smoothstep(.482,.495,max(f.x,f.y));c=c*c*.9*(.80+.16*h(floor(q))+.35*(fb(wp.xz*1.3)-.4));c*=mix(1.,.62,m*near);}
else if(mt==18){vec2 q=u*.62,f=abs(fract(q)-.5);float m=smoothstep(.485,.497,max(f.x,f.y));float ve=abs(fb(u*.9+fb(u*1.7)*2.)-.46);c*=.90+.10*h(floor(q));c*=mix(vec3(1.),vec3(.80,.77,.74),smoothstep(.05,.0,ve)*.7);c*=mix(1.,.72,m*near);gl=60.;ref=.55;}
else if(mt==19){c*=.82+.3*fb(wp.xz*.6)+.10*(ns(wp.xz*40.)-.5)*near;}
else if(mt==20){float row=wp.y*4.4,cx=u.x*3.4+.5*mod(floor(row),2.);if(abs(n.y)>.6)cx=(wp.x)*3.4+.5*mod(floor(row),2.);c*=.62+.50*smoothstep(0.,.55,fract(row))-.16*smoothstep(.40,.5,abs(fract(cx)-.5))+.22*(h(vec2(floor(cx),floor(row)))-.5);}
else if(mt==4){n=normalize(n+vec3(ns(wp.xz*.8+T*.7)-.5+.6*(ns(wp.xz*2.6-T)-.5),0.,ns(wp.xz*.8-T*.6+9.)-.5+.6*(ns(wp.xz*2.6+T+4.)-.5))*.30*(1.-.75*smoothstep(40.,300.,dist)));c=mix(vec3(.012,.10,.13),c*.55,.35);ref=1.6;gl=260.;}
else if(mt==2)em=1.;
else if(mt==21){float q=u.x/3.6,f=fract(q),y=wp.y-.2,id=h(vec2(floor(q),floor(dot(wp.xz,abs(n.zx))/9.)));c=mix(vec3(dot(c,vec3(.33))),c,.6)*(.8+.3*fb(u*1.4));
 if(y>2.45&&y<3.05&&abs(f-.5)<.45){vec3 k=id<.2?vec3(.55,.03,.02):id<.4?vec3(.02,.16,.09):id<.6?vec3(.70,.42,.03):id<.8?vec3(.03,.06,.22):vec3(.5,.48,.43);c=k;float a=abs(f-.5),t=step(.30,h(vec2(floor(u.x*9.),id)))*step(abs(y-2.75),.12)*step(a,.30)*step(.18,fract(u.x*9.));c=mix(c,id>.8?vec3(.05):vec3(.85,.82,.72),t);if(N>.5)em=.55;}
 else if(y<2.35&&y>.12&&abs(f-.5)<.45){float e=min(.45-abs(f-.5),min(y-.12,2.35-y)/3.6);if(id>.72){c=vec3(.30,.31,.33)*(.65+.5*abs(sin(y*21.)))*(.8+.3*fb(u*3.));gl=20.;}else if(e<.012||abs(f-.62)<.008){c=vec3(.05);}else{float g=h(vec2(floor(u.x*6.),floor(y*3.2)+id*9.)),sh=step(.12,fract(y*3.2));vec3 pr=mix(vec3(.10,.06,.04),mix(vec3(.16,.05,.04),vec3(.05,.10,.13),step(.6,g)),step(.3,g))*(.5+g);c=mix(vec3(.045,.036,.028),pr,sh*step(y,1.7)*.7);c+=vec3(.16,.12,.07)*smoothstep(1.6,2.35,y);ref=1.1;gl=140.;if(N>.5){c*=vec3(3.4,2.5,1.5);em=.7;}}}}
else if(mt==22){float g=smoothstep(.0,.9,fract(wp.y*.31));c=vec3(.022,.032,.042)*(.6+g);gl=160.;ref=1.35;if(N>.5&&h(floor(wp.xz*.35))>.35){c=vec3(.9,.55,.22);em=.8;}}
else c*=.90+.2*fb(u*1.6);
if(mt==0||mt==16||mt==20)c=mix(vec3(dot(c,vec3(.3,.59,.11))),c,.86);
if(G>.5&&mt!=2){c=mix(vec3(1.,.60,.12),c*vec3(1.,.6,.12),.25);met=1.;ref=1.;gl=50.;}
float nl=dot(n,L),s=1.;if(H>.5){vec3 q=sp.xyz*.5+.5;if(q.x>0.&&q.x<1.&&q.y>0.&&q.y<1.&&q.z<1.){s=0.;float a=h(gl_FragCoord.xy)*6.28;mat2 R=mat2(cos(a),sin(a),-sin(a),cos(a));float bi=.0010+.0022*clamp(1.-nl,0.,1.);
 vec2 k[6]=vec2[6](vec2(.3,.1),vec2(-.6,.5),vec2(.1,-.8),vec2(.9,.5),vec2(-.9,-.4),vec2(.2,1.));for(int i=0;i<6;i++)s+=texture(D,vec3(q.xy+R*k[i]*1.5/1536.,q.z-bi));s/=6.;vec2 ed=abs(q.xy-.5);s=mix(s,1.,smoothstep(.44,.5,max(ed.x,ed.y)));}}
float d=clamp((nl+soft)/(1.+soft),0.,1.);vec3 sunc=mix(vec3(2.55,2.28,1.86),vec3(.10,.13,.24),N),amb=mix(mix(vec3(.36,.33,.29),vec3(.50,.62,.82),n.y*.5+.5),mix(vec3(.05,.05,.07),vec3(.05,.065,.13),n.y*.5+.5),N);
vec3 x=c*(1.-met)*(amb+sunc*d*mix(s,1.,.0));if(N>.5){vec2 z=mod(wp.xz+256.,64.)-32.;float w=0.;vec2 q=z-vec2(-25.5,12.);w+=1./(1.+dot(q,q)*.055);q=z-vec2(25.5,12.);w+=1./(1.+dot(q,q)*.055);q=z-vec2(-12.,-25.5);w+=1./(1.+dot(q,q)*.055);q=z-vec2(-12.,25.5);w+=1./(1.+dot(q,q)*.055);w=max(w-.10,0.)*step(max(abs(wp.x),abs(wp.z)),268.)*smoothstep(7.5,3.,wp.y);x+=c*(1.-met*.5)*vec3(1.55,1.08,.58)*w*(.45+.55*max(n.y,0.));
 if(dot(HL.zw,HL.zw)>.5){vec2 k=wp.xz-HL.xy;float f=dot(k,HL.zw),a=abs(dot(k,vec2(HL.w,-HL.z)));if(f>.2)x+=c*vec3(1.5,1.45,1.3)*exp(-f*.055)*smoothstep(1.4+f*.34,.5+f*.10,a)*smoothstep(3.6,.6,wp.y)*smoothstep(.2,2.,f);}}
vec3 rr=reflect(-v,n);float fr=pow(1.-max(dot(n,v),0.),5.);vec3 f0=mix(vec3(sp0),c,met),fs=f0+(1.-f0)*fr*(met>.5?.6:1.);
if(gl>0.){float z=pow(max(dot(n,normalize(L+v)),0.),gl);x+=sunc*fs*z*(gl+8.)*.055*s;}
if(ref>0.){vec3 e=env(met>.5?normalize(rr+n*.12):rr);if(met>.3)e=mix(e,vec3(1.18,1.,.84)*dot(e,vec3(.3,.5,.2)),.75)*1.7;x+=e*fs*min(ref,1.)*(ref>1.?ref:1.)*mix(.72,1.,s);}
if(mt==12||mt==11)x+=c*fr*.35*(amb+sunc*.25*s);
if(mt==2)x=c*(1.15+N*.6);else x=mix(x,c*1.15,em);
vec3 fd=sky(normalize(vec3(-v.x,.03,-v.z)));float f=1.-exp(-pow(dist/330.,1.7));x=mix(x,fd,f*.92);
o=vec4(pow(aces(x*.60),vec3(1./2.2)),A);}`;
var ZV = '#version 300 es\nlayout(location=0) in vec3 p;' + SKIN + 'uniform mat4 V,W;void main(){' + SKM + 'gl_Position=V*M*vec4(p*Q,1.);}', ZF = '#version 300 es\nprecision mediump float;void main(){}';
function prog(v, f, names) {
	var P = gl.createProgram(); [[gl.VERTEX_SHADER, v], [gl.FRAGMENT_SHADER, f]].forEach(function (s) { var o = gl.createShader(s[0]); gl.shaderSource(o, s[1]); gl.compileShader(o); if (!gl.getShaderParameter(o, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(o)); gl.attachShader(P, o); });
	gl.linkProgram(P); var u = { P: P }; names.forEach(function (n) { u[n] = gl.getUniformLocation(P, n); }); u.q = u.k = -1; return u;
}

/* ---------- city ---------- */
var NB = 8, P = 64, RW = 14, HALF = NB * P / 2, EDGE = 322, blocks = [], solids = [], cells = {}, places = [];
function X(i) { return (i - NB / 2) * P; }
function solid(x, z, w, d, h) { var s = { a: x - w / 2, b: x + w / 2, c: z - d / 2, d: z + d / 2, h: h }; solids.push(s); for (var i = M.floor((s.a - 3) / 32); i <= M.floor((s.b + 3) / 32); i++) for (var j = M.floor((s.c - 3) / 32); j <= M.floor((s.d + 3) / 32); j++) (cells[i + ',' + j] = cells[i + ',' + j] || []).push(s); }
function near(x, z) { return cells[M.floor(x / 32) + ',' + M.floor(z / 32)] || []; }
function slab(x, z) { var fx = ((x + HALF) % P + P) % P, fz = ((z + HALF) % P + P) % P; return abs(x) < HALF && abs(z) < HALF && fx > RW / 2 && fx < P - RW / 2 && fz > RW / 2 && fz < P - RW / 2; }
function ground(x, z, y) { var g = slab(x, z) ? .235 : 0; near(x, z).forEach(function (s) { if (x > s.a && x < s.b && z > s.c && z < s.d && s.h <= y + .6 && s.h > g) g = s.h; }); return g; }
/* push a circle out of buildings; returns the push normal or null */
function bump(o, r, y) {
	var hit = null; near(o.x, o.z).forEach(function (s) { if (s.h <= y + .55) return; var qx = clamp(o.x, s.a, s.b), qz = clamp(o.z, s.c, s.d), dx = o.x - qx, dz = o.z - qz, l = hyp(dx, dz); if (l >= r) return;
		if (l > .0001) { dx /= l; dz /= l; o.x += dx * (r - l); o.z += dz * (r - l); } else { var e = [o.x - s.a, s.b - o.x, o.z - s.c, s.d - o.z], k = e.indexOf(min.apply(M, e)); dx = [-1, 1, 0, 0][k]; dz = [0, 0, -1, 1][k]; o.x += dx * (e[k] + r); o.z += dz * (e[k] + r); } hit = [dx, dz]; });
	['x', 'z'].forEach(function (k) { if (abs(o[k]) > EDGE) { hit = k === 'x' ? [-M.sign(o.x), 0] : [0, -M.sign(o.z)]; o[k] = clamp(o[k], -EDGE, EDGE); } }); return hit;
}
function leafy(m, x, y, z, R, n, a, b) { for (var i = 0; i < n; i++) { var u = rnd() * 2 - 1, f = rnd() * 6.283, q = M.sqrt(1 - u * u), d = [q * cos(f), u, q * sin(f)], k = R * (.62 + .42 * rnd()), c = [x + d[0] * k, y + d[1] * k * .82, z + d[2] * k], s = R * (.15 + .12 * rnd()), e = rnd() * 6.283, t = [cos(e) * s, (rnd() - .5) * s, sin(e) * s], w = [-t[2] * .6, s * (.5 + .5 * rnd()), t[0] * .6], l = .5 + .5 * d[1], h = [0, 1, 2].map(function (j) { return a[j] + (b[j] - a[j]) * (l * .7 + rnd() * .3); }); m.quad([c[0] - t[0], c[1] - t[1], c[2] - t[2]], [c[0] - w[0], c[1] - w[1], c[2] - w[2]], [c[0] + t[0], c[1] + t[1], c[2] + t[2]], [c[0] + w[0], c[1] + w[1], c[2] + w[2]], d, h, 17); } }
function tree(m, x, z, s) { s = s || 1; var a = hex('#2c5423'), b = hex('#7fa044'), g = '#6b5140'; m.cyl(x, .1, z, .24 * s, .15 * s, 2.3 * s, g, 0, 8); for (var i = 0; i < 4; i++) { var f = i * 1.57 + rnd(), r = (.9 + .4 * rnd()) * s, y = (3 + .5 * rnd()) * s, cx = x + cos(f) * r, cz = z + sin(f) * r, c = hex(g); m.quad([x - .06, 2.1 * s, z], [x + .06, 2.1 * s, z], [cx + .03, y, cz], [cx - .03, y, cz], [0, 0, 1], c); leafy(m, cx, y, cz, 1.15 * s, 90, a, b); } leafy(m, x, 4.2 * s, z, 1.35 * s, 130, a, b); solid(m.ox + x, m.oz + z, .7, .7, 3); }
function palm(m, x, z) {
	var H = 6 + rnd() * 1.4, lx = (rnd() - .5) * .8, k; for (k = 0; k < 7; k++) m.cyl(x + lx * k / 7 * k / 7, H * k / 7, z, .25 - k * .013, .20 - k * .013, H / 7 + .02, k % 2 ? '#8d7458' : '#7c6349', 0, 8); x += lx;
	for (var i = 0; i < 13; i++) { var f = i / 13 * 6.283 + rnd() * .3, c = cos(f), s = sin(f), up = .3 + (i % 3) * .55, len = 2.9 + rnd() * .7, pr = null; for (var t = 0; t <= 9; t++) { var u = t / 9, o = [x + c * len * u, H + up * u * 1.6 - 2.5 * u * u, z + s * len * u]; if (pr) { var w = .85 * M.sin(.35 + u * 2.6), col = hex(i % 2 ? '#4c7a34' : '#6d9640'); [-1, 1].forEach(function (e) { m.tri(pr, o, [o[0] - s * e * w + c * .35, o[1] - .34 * w, o[2] + c * e * w + s * .35], [c * .2 - s * e * .3, .85, s * .2 + c * e * .3], col, 17); }); } pr = o; } }
	solid(m.ox + x, m.oz + z, .7, .7, 6);
}
function lamp(m, x, z, dx, dz) { m.box(x, .2, z, .16, 5.6, .16, '#3b4157'); m.box(x + dx * .8, 5.7, z + dz * .8, .2 + abs(dx) * 1.7, .12, .2 + abs(dz) * 1.7, '#3b4157'); m.box(x + dx * 1.5, 5.56, z + dz * 1.5, .5, .14, .5, '#ffe9ae', GLOW); }
function tower(m, x, z, w, d, h, col, trim) { m.box(x, .2, z, w, h, d, col, WIN, '#9aa0ae'); m.box(x, .2, z, w + .5, 3.2, d + .5, trim, 21); m.box(x, h + .2, z, w + .6, .7, d + .6, trim); m.box(x + w * .18, h + .9, z - d * .15, w * .3, 1.8, d * .3, '#8b91a1'); solid(m.ox + x, m.oz + z, w + .5, d + .5, h + .9); }
function house(m, x, z, col, roof) { m.box(x, .2, z, 9, 3.6, 8, col); m.box(x, .2, z + 4.02, 1.5, 2.4, .1, '#6a3f28'); [-2.8, 2.8].forEach(function (e) { m.box(x + e, 1.3, z + 4.02, 1.7, 1.4, .1, '#8fc4e2', 22); m.box(x + e, 1.3, z - 4.02, 1.7, 1.4, .1, '#8fc4e2', 22); });
	var r = hex(roof), R = 20, y = 3.8, t = 6.2, a = x - 5, b = x + 5, e = z - 4.6, f = z + 4.6; m.quad([a, y, f], [b, y, f], [b, t, z], [a, t, z], [0, .88, .46], r, R); m.quad([b, y, e], [a, y, e], [a, t, z], [b, t, z], [0, .88, -.46], r, R); m.tri([b, y, f], [b, y, e], [b, t, z], [1, 0, 0], hex(col)); m.tri([a, y, e], [a, y, f], [a, t, z], [-1, 0, 0], hex(col)); solid(m.ox + x, m.oz + z, 9.4, 8.6, 4.6); }
function fountain(m, x, z, r) { m.cyl(x, .2, z, r, r, .9, '#ece5d4', 0, 20); m.cyl(x, 1.11, z, r - .5, r - .5, .02, '#4fb8dc', SEA, 20); m.cyl(x, .8, z, .5, .3, 2, '#e8c04c', GLOSS, 8); m.cyl(x, 2.7, z, 1.6, 1.8, .25, '#ece5d4', 0, 12); m.ball(x, 3.3, z, .5, .7, .5, '#bfeaf7', GLOW, 8); solid(m.ox + x, m.oz + z, r * 1.75, r * 1.75, 1.2); }
var SP = {
	mansion: function (m) {
		m.flat(0, .24, 0, 46, 46, '#e4d8bf'); [[-15, 6], [15, 6]].forEach(function (g) { m.flat(g[0], .27, g[1], 13, 18, '#59a85a'); });
		m.box(0, .2, -14, 34, 8.4, 11, '#f5ecd9', 0, '#d9cdb4'); [-19, 19].forEach(function (x) { m.box(x, .2, -9.5, 7, 6.6, 19, '#efe3cb', 0, '#d9cdb4'); solid(m.ox + x, m.oz - 9.5, 7.2, 19.2, 6.8); }); solid(m.ox, m.oz - 14, 34, 11, 8.6);
		m.box(0, 8.5, -14, 35, .7, 12, '#e2b12f', GLOSS); m.box(0, 6.6, -6.6, 15, .7, 5, '#f5ecd9'); m.box(0, 7.3, -4.3, 15, .5, .3, '#e2b12f', GLOSS);
		[-6.6, -2.7, 2.7, 6.6].forEach(function (x) { m.cyl(x, .2, -4.9, .55, .48, 6.4, '#fffaf0', 0, 12); m.box(x, .2, -4.9, 1.4, .5, 1.4, '#e2b12f', GLOSS); solid(m.ox + x, m.oz - 4.9, 1.2, 1.2, 6.4); });
		m.box(0, .2, -8.45, 4, 4.2, .15, '#7b1f1a', GLOSS); m.box(0, .2, -8.42, .12, 4.2, .2, '#e2b12f', GLOSS); [-13, -9, 9, 13].forEach(function (x) { m.box(x, 1.2, -8.42, 2.1, 2.3, .12, '#7fb9dc', 22); m.box(x, 5, -8.42, 2.1, 2, .12, '#7fb9dc', 22); });
		/* our own crest: a red panel with a crown */
		m.box(0, 9.2, -9, 8, 5, .5, '#c5251b'); m.box(0, 10, -8.7, 4.4, .8, .2, '#ffc425', GLOSS); [-1.8, 0, 1.8].forEach(function (x) { m.tri([x - 1, 10.7, -8.6], [x + 1, 10.7, -8.6], [x, x ? 12.4 : 13, -8.6], [0, 0, 1], hex('#ffc425'), GLOSS); });
		[-1, 1].forEach(function (e) { m.box(e * 19, 6.8, -9.5, 7.6, .6, 19.6, '#e2b12f', GLOSS); [-15, -9.5, -4].forEach(function (z) { [1.2, 4.1].forEach(function (y) { m.box(e * 15.44, y, z, .12, 1.9, 2.2, '#7fb9dc', 22); m.box(e * 22.56, y, z, .12, 1.9, 2.2, '#7fb9dc', 22); }); }); [-1.6, 1.6].forEach(function (x) { [1.2, 4.1].forEach(function (y) { m.box(e * 19 + x, y, .04, 1.7, 1.9, .12, '#7fb9dc', 22); }); }); });
		fountain(m, 0, 8, 4.2); [-8.5, 8.5].forEach(function (x) { m.box(x, .2, -2, 1.8, 1.5, 1.8, '#fffaf0'); solid(m.ox + x, m.oz - 2, 1.8, 1.8, 3.6); });
		[-1, 1].forEach(function (e) { m.box(e * 14.7, .2, 22.6, 17, 1.7, .5, '#f5ecd9', 0, '#e2b12f'); solid(m.ox + e * 14.7, m.oz + 22.6, 17, .5, 2); m.box(e * 23, .2, 0, .5, 1.7, 45, '#f5ecd9', 0, '#e2b12f'); solid(m.ox + e * 23, m.oz, .5, 45, 2); m.box(e * 6.4, .2, 22.6, 1.2, 3.4, 1.2, '#e2b12f', GLOSS); }); [-20, -11, 11, 20].forEach(function (x) { palm(m, x, 18); });
	},
	stadium: function (m) { m.flat(0, .25, 0, 34, 24, '#4ca654'); m.flat(0, .28, 0, .4, 24, '#ffffff'); m.cyl(0, .26, 0, 4, 4, .02, '#7cc47f', 0, 20); for (var i = 0; i < 3; i++) { [-1, 1].forEach(function (e) { m.box(0, .2, e * (15 + i * 2.2), 40, 1.4 + i * 1.5, 2.2, i % 2 ? '#d8261c' : '#17307a'); m.box(e * (20 + i * 1.3), .2, 0, 1.3, 1.4 + i * 1.5, 28, i % 2 ? '#17307a' : '#ffc425'); }); } [-1, 1].forEach(function (e) { solid(m.ox, m.oz + e * 17.2, 40, 6.6, 4.4); solid(m.ox + e * 21.3, m.oz, 3.9, 28, 4.4); [-1, 1].forEach(function (q) { m.box(e * 22, .2, q * 21, .5, 13, .5, '#5a617a'); m.box(e * 22, 13, q * 21, 3.4, 1.6, .5, '#fff6d0', GLOW); }); }); },
	park: function (m) { m.flat(0, .24, 0, 46, 46, '#5cab5a'); m.flat(0, .26, 0, 46, 3, '#dccfae'); m.flat(0, .27, 0, 3, 46, '#dccfae'); fountain(m, 0, 0, 5); for (var i = 0; i < 18; i++) { var x = -20 + rnd() * 40, z = -20 + rnd() * 40; if (abs(x) > 4 && abs(z) > 4 && hyp(x, z) > 9) tree(m, x, z, .8 + rnd() * .5); } },
	showroom: function (m) { m.flat(0, .24, 0, 46, 46, '#cfd3de'); m.box(0, .2, -9, 36, 7, 18, '#aedcf1', 22, '#ffffff'); m.box(0, 7.2, -9, 38, 1.2, 20, '#d8261c'); for (var i = -3; i < 4; i++) m.box(i * 6, .2, .1, .3, 7, .3, '#ffffff'); solid(m.ox, m.oz - 9, 36, 18, 8.4); },
	police: function (m) { m.flat(0, .24, 0, 46, 46, '#b9bfce'); m.box(0, .2, -9, 30, 9, 15, '#e9ecf4', WIN, '#17307a'); m.box(0, 9.2, -9, 31, 1, 16, '#17307a'); m.box(0, .2, -.8, 7, 4, 2, '#17307a'); m.box(-1, 10.2, -2, 1.6, .7, .8, '#ff3b30', GLOW); m.box(1, 10.2, -2, 1.6, .7, .8, '#3b7bff', GLOW); solid(m.ox, m.oz - 9, 30, 15, 10.2); solid(m.ox, m.oz - .8, 7, 2, 4); },
	school: function (m) { m.flat(0, .24, 0, 46, 46, '#d9c79a'); m.box(0, .2, -12, 38, 7, 10, '#f3b84a', WIN, '#b5482c'); m.box(0, 7.2, -12, 39, .8, 11, '#b5482c'); m.box(0, .2, -7, 6, 9.4, 3, '#fff3d6', 0, '#b5482c'); m.box(0, 7, -5.45, 1.8, 1.8, .1, '#ffffff', GLOW); solid(m.ox, m.oz - 12, 38, 10, 8); solid(m.ox, m.oz - 7, 6, 3, 9.6); m.flat(8, .27, 10, 20, 14, '#5cab5a'); tree(m, -16, 12); tree(m, -10, 16); },
	petrol: function (m) { m.flat(0, .24, 0, 46, 46, '#aab0bf'); m.box(0, 5, 4, 24, .9, 14, '#d8261c', 0, '#ffffff'); [-8, 8].forEach(function (x) { m.box(x, .2, 4, .7, 4.8, .7, '#ffffff'); m.box(x + 2, .2, 4, 1.1, 1.9, .9, '#ffc425', GLOSS); solid(m.ox + x + 1, m.oz + 4, 3.4, 1, 2.2); }); m.box(0, .2, -14, 20, 4.6, 9, '#f6f2e6', 0, '#17307a'); m.box(0, 1, -9.4, 14, 2.2, .1, '#8fc4e2', 22); solid(m.ox, m.oz - 14, 20, 9, 5); }
};
var special = { '3,4': ['mansion', 'Sheru Mansion'], '1,2': ['stadium', 'Stadium'], '5,5': ['park', 'City Park'], '5,2': ['showroom', 'Car Showroom'], '2,6': ['police', 'Police Station'], '6,3': ['school', 'School'], '1,5': ['petrol', 'Petrol Pump'], '6,6': ['park', 'Lotus Garden'] };
var TC = ['#d9b38c', '#c9d3e2', '#e6d7b8', '#b9c7d6', '#d99a7c', '#a9b7a0', '#e3c1a4', '#8fa3bd'], TT = ['#7b4b34', '#17307a', '#b5482c', '#40506e', '#e9e2d0'];
function buildCity() {
	var g = new Mesh(); g.flat(0, -.4, 0, 2400, 2400, '#2f8fbd', SEA); g.flat(0, -.12, 0, 660, 660, '#ecd9a6'); g.flat(0, -.06, 0, 572, 572, '#69ad5c'); g.flat(0, 0, 0, NB * P + RW, NB * P + RW, '#4a4e5c');
	for (var i = 0; i <= NB; i++) for (var j = 0; j < NB; j++) { for (var k = 0; k < 6; k++) { var q = X(j) + 13 + k * 7.6; g.flat(X(i), .03, q, .25, 3, '#f1efe4'); g.flat(q, .03, X(i), 3, .25, '#f1efe4'); } for (k = 0; k < 6; k++) { var o = X(i) - 5.5 + k * 2.2; [8.6, P - 8.6].forEach(function (e) { g.flat(o, .035, X(j) + e, 1.1, 2.2, '#f1efe4'); g.flat(X(j) + e, .035, o, 2.2, 1.1, '#f1efe4'); }); } }
	blocks.push({ x: 0, z: 0, m: g.done(), far: true });
	for (i = 0; i < NB; i++) for (j = 0; j < NB; j++) {
		var m = new Mesh(), cx = X(i) + P / 2, cz = X(j) + P / 2, sp = special[i + ',' + j]; m.ox = cx; m.oz = cz; m.box(0, -.1, 0, P - RW, .3, P - RW, '#c8cad3');
		if (sp) { SP[sp[0]](m); places.push({ n: sp[1], x: cx, z: cz + P / 2 - 3.5, bx: cx, bz: cz }); }
		else { var d = hyp(i - 3.5, j - 3.5), t = rnd();
			if (d < 2.4) { m.flat(0, .23, 0, 44, 44, '#b7bac6'); [[-11, -11], [11, -11], [-11, 11], [11, 11]].forEach(function (e) { if (rnd() < .12) { m.flat(e[0], .25, e[1], 19, 19, '#5cab5a'); tree(m, e[0], e[1], 1.3); } else tower(m, e[0], e[1], 14 + rnd() * 4, 14 + rnd() * 4, 13 + M.floor(rnd() * 9) * 3.4, TC[M.floor(rnd() * 8)], TT[M.floor(rnd() * 5)]); }); }
			else if (t < .62) { m.flat(0, .23, 0, 45, 45, '#6fb562'); for (var a = -1; a < 2; a++) { house(m, a * 14.5, 14, TC[M.floor(rnd() * 8)], pick2(['#b5482c', '#8a3a2a', '#40506e'])); house(m, a * 14.5, -12, TC[M.floor(rnd() * 8)], pick2(['#b5482c', '#a8622e', '#40506e'])); if (rnd() < .8) tree(m, a * 14.5 + 6.5, 1, .9); } }
			else { m.flat(0, .23, 0, 45, 45, '#c2b89f'); for (a = 0; a < 4; a++) { var h = 6 + M.floor(rnd() * 3) * 3.4; tower(m, -16.5 + a * 11, 12, 10, 14, h, TC[M.floor(rnd() * 8)], TT[M.floor(rnd() * 5)]); m.box(-16.5 + a * 11, 3, 20.2, 8.5, .25, 2.4, ['#d8261c', '#ffc425', '#1e8a5a', '#17307a'][a]); } tower(m, -8, -11, 22, 14, 16.8, TC[M.floor(rnd() * 8)], '#40506e'); tree(m, 14, -10); tree(m, 18, -16); } }
		[[-1, 0], [1, 0], [0, -1], [0, 1]].forEach(function (e) { var s = P / 2 - RW / 2 - 1; lamp(m, e[0] ? e[0] * s : -12, e[1] ? e[1] * s : 12, e[0], e[1]); });
		blocks.push({ x: cx, z: cz, m: m.done() });
	}
	/* beach palms */
	for (i = 0; i < 4; i++) { var b = new Mesh(), bx = [0, 0, 300, -300][i], bz = [300, -300, 0, 0][i]; b.ox = bx; b.oz = bz; for (a = -8; a <= 8; a++) palm(b, bx ? (rnd() - .5) * 18 : a * 32 + rnd() * 9, bx ? a * 32 + rnd() * 9 : (rnd() - .5) * 18); blocks.push({ x: bx, z: bz, m: b.done(), long: 1 }); }
	function pick2(a) { return a[M.floor(rnd() * a.length)]; }
}

/* ---------- models ---------- */
/* top in km/h, p is power for the weight, mu is tyre grip, awd is the share sent to the front, z is 0 to 100 km/h in seconds */
var MD = {}, CARS = {
	gold: { n: 'Royal Gold', col: '#dd9a12', kind: 'sup', top: 290, p: 235, mu: 1.55, z: 3.4, cost: 0 },
	suv: { n: 'White Boss SUV', col: '#f6f3ea', kind: 'suv', top: 230, p: 150, mu: 1.35, awd: .45, z: 4.4, cost: 1500 },
	s2: { n: 'Chhota Sher', col: '#1668c4', kind: 's2', top: 285, p: 225, mu: 1.5, z: 3.5, cost: 2500 },
	red: { n: 'Red Rocket', col: '#d8261c', kind: 'sup', top: 325, p: 320, mu: 1.6, z: 3.2, cost: 4000 },
	tk: { n: 'Toofan', col: '#eceef0', kind: 'tk', top: 265, p: 220, mu: 1.5, z: 3.5, cost: 5000 },
	s4: { n: 'Sultan Coupe', col: '#c9b800', kind: 's4', top: 290, p: 235, mu: 1.52, z: 3.4, cost: 6000 },
	royal: { n: 'Blue Royale', col: '#17307a', kind: 'sed', top: 280, p: 215, mu: 1.5, z: 3.5, cost: 8000 },
	s5: { n: 'Badshah', col: '#7d0f1e', kind: 's5', top: 305, p: 270, mu: 1.55, awd: .35, z: 2.8, cost: 9000 },
	s4c: { n: 'Sultan Track', col: '#0f4a2c', kind: 's4c', top: 302, p: 275, mu: 1.65, awd: .15, z: 2.6, cost: 10000 },
	s8: { n: 'Maharaja GT', col: '#3d1c74', kind: 's8', top: 310, p: 280, mu: 1.6, awd: .35, z: 2.7, cost: 14000 },
	df: { n: 'Jungle King', col: '#4d5a45', kind: 'df', top: 210, p: 165, mu: 1.32, awd: .5, off: 1, z: 4.4, cost: 7000 },
	gw: { n: 'Black Don', col: '#15161a', kind: 'gw', top: 240, p: 230, mu: 1.4, awd: .5, off: 1, z: 3.5, cost: 12000 },
	th: { n: 'Dhoom 4x4', col: '#9c1d17', kind: 'th', top: 170, p: 110, mu: 1.25, awd: .5, off: 1, z: 6.0, cost: 3000 }
};
function carMesh(kind, col, police) {
	var m = new Mesh(), g = '#1d2433', L = 4.6, w = 1.02, B, C, zf, zb, r = .38;
	if (kind === 'sup') { B = [[-2.25, .82, .92, 1], [-1.5, .9, 1, 1.02], [.5, .78, 1, 1.02], [1.7, .6, .94, 1], [2.3, .42, .8, .92]]; C = [[-1.5, .88, .8, .86], [-.55, 1.2, .66, .86], [.15, 1.2, .64, .86], [1.15, .72, .84, .9]]; }
	else if (kind === 'suv') { B = [[-2.3, 1.08, 1, 1.04], [-1, 1.1, 1.02, 1.04], [1.1, 1.08, 1.02, 1.04], [2.2, .98, .98, 1.02], [2.32, .8, .96, 1]]; C = [[-2.2, 1.08, .92, .96], [-2, 1.85, .84, .96], [.5, 1.85, .84, .96], [1.15, 1.08, .92, .96]]; r = .46; }
	else { B = [[-2.25, .86, .92, .98], [-1.4, .92, .98, 1], [1, .9, .98, 1], [2, .76, .94, .98], [2.25, .6, .88, .94]]; C = [[-1.7, .9, .86, .9], [-1.05, 1.42, .74, .9], [.25, 1.42, .74, .9], [1.1, .9, .86, .9]]; }
	m.shell(B, .28, col, GLOSS); m.shell(C, .6, g, GLOSS);
	var t = C[1], u = C[2]; m.box(0, t[1] - .02, (t[0] + u[0]) / 2, t[2] * 2 + .02, .06, u[0] - t[0] + .1, police ? '#f4f5f8' : col, GLOSS);
	m.box(0, .2, 0, 1.9, .14, 4.2, '#14161c'); zf = B[B.length - 1]; zb = B[0];
	[-1, 1].forEach(function (e) { m.box(e * zf[2] * .72, zf[1] - .13, zf[0] - .02, .42, .14, .1, '#fff7d8', GLOW); m.box(e * .66, zb[1] - .24, zb[0] - .02, .46, .13, .08, '#ff3326', GLOW); m.box(e * 1.08, B[2][1] + .02, .75, .24, .14, .2, col, GLOSS); });
	if (kind === 'sup') { m.box(0, 1.16, -2.05, 1.8, .06, .4, g, GLOSS); m.box(-.7, .84, -2.05, .07, .34, .2, g); m.box(.7, .84, -2.05, .07, .34, .2, g); }
	if (kind === 'suv') m.box(0, .5, 2.32, 1.2, .36, .08, '#e2b12f', GLOSS);
	if (police) { m.box(-.36, 1.47, -.4, .6, .16, .3, '#ff3b30', GLOW); m.box(.36, 1.47, -.4, .6, .16, .3, '#3b7bff', GLOW); [-1, 1].forEach(function (e) { m.box(e * 1, .5, -.1, .03, .3, 2.2, '#f4f5f8'); }); }
	return { mesh: m, r: r };
}
var R3 = null, KIND = { sup: { r: .335, wz: [1.36, -1.32], x: .795 }, sed: { r: .335, wz: [1.40, -1.38], x: .765 }, suv: { r: .39, wz: [1.44, -1.42], x: .795 }, s2: { r: .34, wz: [1.40, -1.35], x: .80 }, s4: { r: .35, wz: [1.45, -1.40], x: .81 }, s4c: { r: .35, wz: [1.45, -1.40], x: .81 }, s5: { r: .355, wz: [1.50, -1.48], x: .815 }, s8: { r: .355, wz: [1.46, -1.38], x: .825 }, tk: { r: .345, wz: [1.27, -1.22], x: .81 }, df: { r: .41, wz: [1.50, -1.46], x: .83 }, gw: { r: .40, wz: [1.42, -1.44], x: .80 }, th: { r: .40, wz: [1.22, -1.20], x: .80 } };
['s2', 's4', 's4c', 's5', 's8', 'tk'].forEach(function (k) { KIND[k].wh = 'spw'; KIND[k].base = k === 's5' ? 'sed' : 'sup'; KIND[k].wr = .35; });
['df', 'gw', 'th'].forEach(function (k) { KIND[k].wh = 'ofw'; KIND[k].base = 'suv'; KIND[k].wr = .41; KIND[k].tall = 1.7; });
function lin(h) { return hex(h).map(function (v) { return M.pow(v / 255, 2.2); }); }
function carPair(kind, col, police) { var a = carMesh(KIND[kind].base || kind, col, police), rim = kind !== 'sed' && kind !== 'suv' ? '#e6e8ee' : '#b9bdc9', w = new Mesh().wheel(0, 0, 0, a.r, .28, rim).done(), body = a.mesh.done(); return { body: body, wheel: w, r: a.r, kind: kind, tint: lin(col), police: police }; }
function person(shirt, pants, skin, hair) {
	return { torso: new Mesh().box(0, .9, 0, .52, .66, .3, shirt).box(0, 1.55, 0, .16, .12, .16, skin).ball(0, 1.8, 0, .19, .22, .19, skin).ball(0, 1.88, -.04, .21, .19, .2, hair).done(), arm: new Mesh().box(0, -.36, 0, .15, .38, .17, shirt).box(0, -.62, 0, .12, .27, .13, skin).done(), leg: new Mesh().box(0, -.82, 0, .2, .84, .22, pants).box(0, -.9, .05, .2, .12, .34, '#22252f').done(), sh: .35, hip: .13, hy: .92, sy: 1.5, m: hair === '#w' ? 'woman' : 'man', t1: lin(shirt), t2: lin(pants), t3: lin(skin) };
}
function lion() {
	var W = '#fdfcf8', G = '#f0b91d', t = new Mesh().box(0, .92, 0, .62, .74, .36, W).box(0, 1.02, .185, .2, .62, .03, '#17307a').box(0, .88, 0, .64, .09, .38, G, GLOSS);
	[-1, 1].forEach(function (e) { t.box(e * .13, 1.02, .2, .05, .62, .03, G, GLOSS); t.box(e * .3, 1.58, 0, .2, .1, .36, W); t.ball(e * .07, 1.42, .23, .04, .1, .03, G, GLOSS, 6); }); t.ball(0, 1.3, .24, .08, .08, .04, G, GLOSS, 8);
	/* mane, face, glasses, crown */
	for (var i = 0; i < 11; i++) { var a = i / 11 * 2 * PI; t.ball(cos(a) * .27, 1.93 + sin(a) * .29, -.03, .15, .16, .16, i % 2 ? '#ffffff' : '#dfe6f5', 0, 6); } t.ball(0, 1.93, -.14, .33, .36, .24, '#eef2fb'); t.ball(0, 1.58, .02, .24, .2, .2, '#ffffff', 0, 7);
	t.ball(0, 1.95, .08, .22, .26, .2, '#fff3dc'); t.ball(0, 1.85, .25, .12, .09, .1, '#ffffff'); t.ball(0, 1.9, .34, .055, .04, .04, '#1a1d2e', 0, 6);
	[-1, 1].forEach(function (e) { t.box(e * .1, 1.96, .25, .16, .1, .05, '#14161f', GLOSS); t.box(e * .19, 2, .16, .03, .03, .2, G, GLOSS); t.ball(e * .24, 2.2, -.02, .08, .09, .05, '#fff3dc', 0, 6); }); t.box(0, 2.03, .26, .36, .025, .05, G, GLOSS);
	t.cyl(0, 2.2, 0, .18, .2, .1, G, GLOSS, 10); for (i = 0; i < 5; i++) { a = i / 5 * 2 * PI + PI / 2; var x = cos(a) * .18, z = sin(a) * .18; t.cyl(x, 2.29, z, .07, .005, .17, G, GLOSS, 5); t.ball(x, 2.47, z, .03, .03, .03, '#d8261c', GLOW, 5); }
	return { torso: t.done(), arm: new Mesh().box(0, -.62, 0, .18, .66, .2, W).box(0, -.64, 0, .2, .07, .22, G, GLOSS).ball(0, -.72, 0, .1, .11, .1, '#fff3dc').done(), leg: new Mesh().box(0, -.84, 0, .24, .88, .26, W).box(0, -.93, .06, .24, .13, .42, '#ffffff', GLOSS).done(), sh: .4, hip: .16, hy: .94, sy: 1.6, m: 'lion', t1: [1, 1, 1], t2: [1, 1, 1], t3: [1, 1, 1] };
}
function buildModels() {
	MD.lion = lion(); MD.guard = person('#14151a', '#111217', '#8f6244', '#111111'); MD.peds = [person('#d8261c', '#2b3350', '#9c6a48', '#1b1b22'), person('#1e8a5a', '#6b5a48', '#b98058', '#241a16'), person('#ffc425', '#17307a', '#8a5a3c', '#15151a'), person('#e9edf6', '#40506e', '#c08a62', '#2a211c'), person('#a94f9c', '#2a2a36', '#a5714d', '#1b1b22')]; MD.peds.push.apply(MD.peds, [['#c2185b', '#e8dcc0'], ['#0f7b6c', '#f0e6cf'], ['#e08a1e', '#7a1f3d'], ['#5a3fa0', '#d9d2ea']].map(function (c, i) { var p = person(c[0], c[1], ['#b98058', '#9c6a48', '#c89468', '#a5714d'][i], '#1b1b22'); p.m = 'woman'; return p; })); MD.cop = person('#b9925a', '#8d6d40', '#a5714d', '#7a2320');
	Object.keys(CARS).forEach(function (k) { MD[k] = carPair(CARS[k].kind, CARS[k].col); });
	MD.traffic = [['sed', '#e6e8ee'], ['sed', '#7f1d1d'], ['suv', '#40506e'], ['sed', '#e0a615'], ['suv', '#1e6a4a'], ['sed', '#5f7fa8']].map(function (c) { return carPair(c[0], c[1]); }); MD.police = carPair('sed', '#17307a', true);
	MD.bar = new Mesh().box(0, 1.43, -.35, 1.05, .05, .3, '#1a1c22').box(-.3, 1.47, -.35, .42, .1, .22, '#ff2a20', GLOW).box(.3, 1.47, -.35, .42, .1, .22, '#2a5bff', GLOW).done(); MD.cash = new Mesh().box(0, 0, 0, .9, .42, .1, '#2f9e5c').box(0, .02, 0, .22, .38, .13, '#f3efdc').done(); MD.beam = new Mesh().cyl(0, 0, 0, 2.6, 2.6, 26, '#ffc425', GLOW, 20).done(); MD.disc = new Mesh().cyl(0, 0, 0, 1, 1, .01, '#10121a', GLOW, 14).done();
	var s = new Mesh(), a = [[1, '#2c78c9'], [.45, '#5a9fde'], [.2, '#9ccaec'], [.05, '#d3e7f2'], [-.2, '#d3e7f2']]; for (var i = 0; i < 4; i++) for (var j = 0; j < 20; j++) { (function (i, j) { function q(k, j) { var y = a[k][0], r = M.sqrt(max(0, 1 - y * y)), f = j / 20 * 2 * PI; return [cos(f) * r * 700, y * 700, sin(f) * r * 700]; } var A = q(i, j), B = q(i, j + 1), C = q(i + 1, j + 1), D = q(i + 1, j), c0 = hex(a[i][1]), c1 = hex(a[i + 1][1]), n = [0, 1, 0]; s.v(A, n, c0, SKY); s.v(B, n, c0, SKY); s.v(C, n, c1, SKY); s.v(A, n, c0, SKY); s.v(C, n, c1, SKY); s.v(D, n, c1, SKY); })(i, j); }
	MD.sky = s.done();
}

function loadModels() {
	if (!HERE || !window.DecompressionStream) return Promise.resolve();
	return fetch(HERE.replace(/game\.js.*/, 'models.bin' + (HERE.split('?')[1] ? '?' + HERE.split('?')[1] : ''))).then(function (r) { if (!r.ok) throw 0; return new Response(r.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer(); }).then(function (b) { return new Promise(function (ok, no) { var im = new Image(); im.onload = function () { ok(im); }; im.onerror = no; im.src = HERE.replace(/game\.js.*/, 'sheru.webp' + (HERE.split('?')[1] ? '?' + HERE.split('?')[1] : '')); }).then(function (im) { R3 = { raw: b, im: im }; }); }).catch(function () { R3 = null; });
}
function unpack() {
	if (!R3) return; var b = R3.raw, tx = gl.createTexture(); gl.activeTexture(gl.TEXTURE3); gl.bindTexture(gl.TEXTURE_2D, tx); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, R3.im); gl.generateMipmap(gl.TEXTURE_2D); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE); var an = gl.getExtension('EXT_texture_filter_anisotropic'); if (an) gl.texParameterf(gl.TEXTURE_2D, an.TEXTURE_MAX_ANISOTROPY_EXT, 4); gl.activeTexture(gl.TEXTURE0); R3 = {}; addModels(b);
	/* the sport cars come in after the game has started */
	fetch(HERE.replace(/game\.js.*/, 'cars.bin' + (HERE.split('?')[1] ? '?' + HERE.split('?')[1] : ''))).then(function (r) { if (!r.ok) throw 0; return new Response(r.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer(); }).then(addModels).catch(function () {});
}
function addModels(b) {
	var n = new DataView(b).getUint32(0, true), H = JSON.parse(new TextDecoder().decode(new Uint8Array(b, 4, n))), o = 4 + n;
	Object.keys(H).forEach(function (k) { var e = H[k], va = gl.createVertexArray(), p = o + e.o; if (/^(lion|man|woman)/.test(k)) rejoin(b, p, e, k[0] === 'l'); gl.bindVertexArray(va); [[0, 3, gl.SHORT, true, 8], [1, 3, gl.BYTE, true, 4], [2, 4, gl.UNSIGNED_BYTE, false, 4], [3, 4, gl.UNSIGNED_BYTE, false, 4]].forEach(function (a) { gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Uint8Array(b, p, e.v * a[4]), gl.STATIC_DRAW); gl.enableVertexAttribArray(a[0]); gl.vertexAttribPointer(a[0], a[1], a[2], a[3], a[4], 0); p += e.v * a[4]; }); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint8Array(b, p, e.i * e.w), gl.STATIC_DRAW); R3[k] = { va: va, i: e.i, s: e.s, t: e.w === 2 ? gl.UNSIGNED_SHORT : gl.UNSIGNED_INT }; }); gl.bindVertexArray(null);
}
/* ---------- state ---------- */
var parked = [], S, me, car, own, traffic, cops, peds, cash, floats, job, cam, keys = {}, joy = { x: 0, y: 0 }, touch = {}, t0 = 0, time = 0, cheat = {}, save = { cash: 0, best: 0, jobs: 0, cars: ['gold'] };
try { save = Object.assign(save, JSON.parse(localStorage.getItem('sheruCity') || '{}')); } catch (e) {}
/* all cars are open on the local copy of the site, and anywhere after dialling 777777 */
function owns(k) { return save.all || /\.local$/.test(location.hostname) || save.cars.indexOf(k) >= 0; }
function store() { save.best = max(save.best, save.cash); try { localStorage.setItem('sheruCity', JSON.stringify(save)); } catch (e) {} }
function money(n) { return '₹' + M.round(n).toLocaleString('en-IN'); }
function earn(n) { save.cash = max(0, save.cash + n); store(); }
function mkCar(id, x, z, h) { return { id: id, md: MD[id], x: x, z: z, y: .2, h: h, v: 0, roll: 0, sc: 1, st: 0, vx: 0, vz: 0, w: 0, ax: 0, al: 0, be: 0, dr: 0, de: 0, gear: 1, shift: 0, rpm: .16, rf: 0, rr: 0, sl: 0, lock: 0, spin: 0, sm: [0, 0], mk: [] }; }
function reset() {
	var hx = X(3) + P / 2, hz = X(4) + P / 2; me = { x: hx + 4.5, z: hz + 15, y: .2, vy: 0, h: PI, sp: 0, A: anim(0), in: false, dance: 0 }; own = mkCar('gold', hx - 1.5, hz + 17.5, PI / 2); car = null; cam = { yaw: PI, pitch: .2, d: 6.2, free: 0, x: 0, y: 5, z: 0 }; S = { stars: 0, cool: 0, bust: 0, hitT: 0, safe: 0, trailT: 0, dr: 0, drT: 0, drE: 0, nos: .5 };
}
function start() {
	reset(); parked = []; var hx = X(3) + P / 2, hz = X(4) + P / 2, sx = X(5) + P / 2, sz = X(2) + P / 2; [['s4', hx - 9.6, hz + 13, .7], ['df', hx + 9.8, hz + 12, -.7], ['s5', hx + 13.5, hz + 14.5, -.7], ['s2', sx - 13, sz + 8, .5], ['tk', sx - 5, sz + 8, .5], ['s8', sx + 4, sz + 8, .5], ['s4c', sx + 13, sz + 8, .5]].forEach(function (p) { parked.push({ x: p[1], z: p[2], y: .24, h: p[3], sc: 1, v: 0, md: MD[p[0]], id: p[0] }); }); traffic = []; for (var i = 0; i < 20; i++) spawnTraffic(true); cops = []; peds = []; for (i = 0; i < 16; i++) { var b = pick(blocks.slice(1, 65)), p = { bx: b.x, bz: b.z, s: M.random() * 192, md: pick(MD.peds), sp: 1.2 + M.random() * .8, d: M.random() < .5 ? 1 : -1, A: anim(M.random() * 5), hop: 0, h: 0 }; peds.push(p); }
	cash = []; for (i = 0; i < 46; i++) cash.push(newCash({})); floats = []; newJob();
}
function newCash(c) { var i = M.floor(M.random() * (NB + 1)), a = -HALF + M.random() * HALF * 2, o = pick([-3.4, 3.4]); if (M.random() < .5) { c.x = X(i) + o; c.z = a; } else { c.z = X(i) + o; c.x = a; } c.y = .7; c.big = M.random() < .15; c.life = 0; return c; }
var DIR = [[0, 1], [1, 0], [0, -1], [-1, 0]];
/* India drives on the left */
function leg(c) { var d = DIR[c.dir], l = [d[1] * 3.4, -d[0] * 3.4]; c.a = [X(c.i) + d[0] * 9 + l[0], X(c.j) + d[1] * 9 + l[1]]; c.b = [X(c.i + d[0]) - d[0] * 9 + l[0], X(c.j + d[1]) - d[1] * 9 + l[1]]; c.stage = 0; }
function okDir(i, j, k) { var a = i + DIR[k][0], b = j + DIR[k][1]; return a >= 0 && b >= 0 && a <= NB && b <= NB; }
function spawnTraffic(first) { for (var n = 0; n < 30; n++) { var c = { i: M.floor(M.random() * (NB + 1)), j: M.floor(M.random() * (NB + 1)), dir: M.floor(M.random() * 4), md: pick(MD.traffic), v: 7, y: 0, sc: 1, top: 8 + M.random() * 4, vx: 0, vz: 0, spin: 0, roll: 0, wait: 0 }; if (!okDir(c.i, c.j, c.dir)) continue; leg(c); var f = M.random(); c.x = c.a[0] + (c.b[0] - c.a[0]) * f; c.z = c.a[1] + (c.b[1] - c.a[1]) * f; c.stage = 1; var d = DIR[c.dir]; c.h = M.atan2(d[0], d[1]); if (hyp(c.x - me.x, c.z - me.z) < (first ? 25 : 110)) continue; if (traffic.some(function (o) { return hyp(o.x - c.x, o.z - c.z) < 12; })) continue; traffic.push(c); return; } }
function spawnCop() { for (var n = 0; n < 40; n++) { var i = M.floor(M.random() * (NB + 1)), j = M.floor(M.random() * (NB + 1)), d = hyp(X(i) - me.x, X(j) - me.z); if (d < 65 || d > 170) continue; var k = pick([0, 1, 2, 3].filter(function (k) { return okDir(i, j, k); })), c = { cop: 1, i: i, j: j, dir: k, md: MD.police, v: 10, y: 0, sc: 1, top: 26, vx: 0, vz: 0, spin: 0, roll: 0, x: X(i), z: X(j), h: 0, stuck: 0 }; leg(c); cops.push(c); return; } }
function newJob() {
	var far = places.filter(function (p) { var d = hyp(p.x - me.x, p.z - me.z); return d > 90 && (!job || p !== job.p); }), p = pick(far.length ? far : places), d = abs(p.x - me.x) + abs(p.z - me.z), kind = pick(['Deliver the gold box to', 'Pick up a parcel at', 'Attend the auction at', 'Drop Chhotu Sheru at', 'Meet your guests at']);
	job = { p: p, t: M.round(d / 9 + 25), pay: M.round((200 + d * 1.6) / 10) * 10, text: kind + ' ' + p.n };
}
function toast(s, big) { ui.toast.textContent = s; ui.toast.className = 'cg-toast on' + (big ? ' big' : ''); clearTimeout(toast.t); toast.t = setTimeout(function () { ui.toast.className = 'cg-toast'; }, big ? 2600 : 1900); }
function stars(n) { if (cheat.nopolice && n > 0) return; var o = S.stars; S.stars = clamp(S.stars + n, 0, 5); S.cool = 0; if (S.stars > o && !o) toast('Police are after you!'); }

/* ---------- sound ---------- */
var AC, eng, eng2, engF, sqF, sqG, wiG, engG, sir, sirG, mute = false;
function sound() { if (AC) { AC.resume(); return; } var C = window.AudioContext || window.webkitAudioContext; if (!C) return; AC = new C(); eng = AC.createOscillator(); eng.type = 'sawtooth'; var f = engF = AC.createBiquadFilter(); f.type = 'lowpass'; f.frequency.value = 420; eng2 = AC.createOscillator(); eng2.type = 'square'; var nb = AC.createBuffer(1, AC.sampleRate, AC.sampleRate), nd = nb.getChannelData(0); for (var q = 0; q < nd.length; q++) nd[q] = M.random() * 2 - 1; var ns = AC.createBufferSource(); ns.buffer = nb; ns.loop = true; sqF = AC.createBiquadFilter(); sqF.type = 'bandpass'; sqF.Q.value = 9; sqG = AC.createGain(); sqG.gain.value = 0; ns.connect(sqF); sqF.connect(sqG); sqG.connect(AC.destination); var wf = AC.createBiquadFilter(); wf.type = 'highpass'; wf.frequency.value = 1400; wiG = AC.createGain(); wiG.gain.value = 0; ns.connect(wf); wf.connect(wiG); wiG.connect(AC.destination); ns.start(); engG = AC.createGain(); engG.gain.value = 0; eng.connect(f); eng2.connect(f); f.connect(engG); engG.connect(AC.destination); eng.start(); eng2.start(); sir = AC.createOscillator(); sir.type = 'triangle'; sirG = AC.createGain(); sirG.gain.value = 0; sir.connect(sirG); sirG.connect(AC.destination); sir.start(); }
function beep(f, g, d, type) { if (!AC || mute) return; var o = AC.createOscillator(), a = AC.createGain(), t = AC.currentTime; o.type = type || 'sine'; o.frequency.setValueAtTime(f, t); o.frequency.exponentialRampToValueAtTime(g, t + d); a.gain.setValueAtTime(.12, t); a.gain.exponentialRampToValueAtTime(.001, t + d); o.connect(a); a.connect(AC.destination); o.start(); o.stop(t + d); }

/* ---------- smoke, sparks and tyre marks ---------- */
var FX = { p: [], n: 0, ring: 0, used: 0 }, SK = 900;
function fxInit() {
	FX.sp = prog(`#version 300 es
layout(location=0) in vec2 q;layout(location=1) in vec4 a;layout(location=2) in vec4 c;uniform mat4 V;uniform vec3 E,X,Y;out vec2 uv;out vec4 k;out float sd;
void main(){sd=fract(a.x*7.13+a.z*3.71)*6.283;uv=q;k=c;float d=distance(E,a.xyz);k.a*=smoothstep(.8,2.8,d)*(1.-smoothstep(120.,170.,d));gl_Position=V*vec4(a.xyz+(X*q.x+Y*q.y)*a.w,1.);}`, `#version 300 es
precision mediump float;in vec2 uv;in vec4 k;in float sd;out vec4 o;
void main(){float r=length(uv);if(r>1.)discard;float t=atan(uv.y,uv.x)+sd;float e=.80+.10*sin(t*3.+sd)+.07*sin(t*5.-sd*2.)+.05*sin(t*8.+r*4.);float a=smoothstep(e,e*.12,r);o=vec4(k.rgb*(.86+.2*uv.y),k.a*a);}`, ['V', 'E', 'X', 'Y']);
	FX.kp = prog(`#version 300 es
layout(location=0) in vec3 p;layout(location=1) in vec2 g;layout(location=2) in float u;uniform mat4 V;uniform float T;uniform vec3 E;out float a;out float w;
void main(){float age=T-g.y;a=g.x*(1.-smoothstep(14.,32.,age))*(1.-smoothstep(90.,150.,distance(E,p)));w=u;gl_Position=V*vec4(p,1.);gl_Position.z-=.0006*gl_Position.w;}`, `#version 300 es
precision mediump float;in float a;in float w;out vec4 o;void main(){float e=smoothstep(1.,.62,abs(w));o=vec4(.035,.035,.042,a*e*(.80+.20*cos(w*9.)));}`, ['V', 'T', 'E']);
	FX.va = gl.createVertexArray(); gl.bindVertexArray(FX.va); gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]), gl.STATIC_DRAW); gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
	FX.buf = gl.createBuffer(); FX.dat = new Float32Array(320 * 8); gl.bindBuffer(gl.ARRAY_BUFFER, FX.buf); gl.bufferData(gl.ARRAY_BUFFER, FX.dat.byteLength, gl.DYNAMIC_DRAW); [1, 2].forEach(function (i) { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, 4, gl.FLOAT, false, 32, (i - 1) * 16); gl.vertexAttribDivisor(i, 1); });
	FX.ka = gl.createVertexArray(); gl.bindVertexArray(FX.ka); FX.kb = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, FX.kb); gl.bufferData(gl.ARRAY_BUFFER, SK * 144, gl.DYNAMIC_DRAW); [[0, 3, 0], [1, 2, 12], [2, 1, 20]].forEach(function (a) { gl.enableVertexAttribArray(a[0]); gl.vertexAttribPointer(a[0], a[1], gl.FLOAT, false, 24, a[2]); }); gl.bindVertexArray(null);
}
/* x, y, z, speed xyz, size, growth, life, colour, alpha */
function puff(x, y, z, vx, vy, vz, s, g, l, r, b, bl, a) { var m = low ? 90 : 320; if (FX.p.length >= m) FX.p.shift(); FX.p.push({ x: x, y: y, z: z, vx: vx, vy: vy, vz: vz, s: s, g: g, t: 0, l: l, r: r, b: b, bl: bl, a: a }); }
function fxStep(dt) { FX.p = FX.p.filter(function (p) { p.t += dt; if (p.t > p.l) return false; var d = M.exp(-1.7 * dt); p.x += p.vx * dt; p.y += p.vy * dt; p.z += p.vz * dt; p.vx *= d; p.vz *= d; p.vy *= d; p.s += p.g * dt; p.g *= M.exp(-.9 * dt); return true; }); }
function mark(c, i, x, y, z, a) {
	var L = c.mk[i]; if (a < .08) { c.mk[i] = null; return; } if (!L) { c.mk[i] = { x: x, z: z }; return; } var dx = x - L.x, dz = z - L.z, l = hyp(dx, dz); if (l < .30) return; if (l > 6) { c.mk[i] = null; return; }
	var w = .125 * c.sc, nx = -dz / l * w, nz = dx / l * w, Y = y + .015, A = [x + nx, z + nz, x - nx, z - nz], q = L.e || [L.x + nx, L.z + nz, L.x - nx, L.z - nz], pa = L.a || 0, d = [], v = function (X, Z, al, u) { d.push(X, Y, Z, al, time, u); };
	v(q[0], q[1], pa, 1); v(q[2], q[3], pa, -1); v(A[0], A[1], a, 1); v(A[0], A[1], a, 1); v(q[2], q[3], pa, -1); v(A[2], A[3], a, -1);
	gl.bindBuffer(gl.ARRAY_BUFFER, FX.kb); gl.bufferSubData(gl.ARRAY_BUFFER, FX.ring * 144, new Float32Array(d)); FX.ring = (FX.ring + 1) % SK; FX.used = min(SK, FX.used + 1); c.mk[i] = { x: x, z: z, e: A, a: a };
}
function wheelAt(c, K, e, z) { var x = e * K.x * c.sc, s = sin(c.h), k = cos(c.h); z *= c.sc; return [c.x + s * z + k * x, c.z + k * z - s * x]; }
function carFx(c, dt, u) {
	var K = KIND[c.md.kind], sp = hyp(c.vx, c.vz), wet = slab(c.x, c.z) ? .35 : 1, a = c.sl * wet * (sp < 6 ? .38 : 1), i = 0;
	[1, -1].forEach(function (e) { var r = wheelAt(c, K, e, K.wz[1]), f = wheelAt(c, K, e, K.wz[0]); mark(c, i++, r[0], c.y, r[1], sp > 1 || c.spin > 1 ? min(.80, max(c.sl, c.lock) * .95) * wet : 0); mark(c, i++, f[0], c.y, f[1], max(c.lock, abs(c.be) > .6 ? .3 : 0) * wet);
		c.sm[e > 0 ? 0 : 1] += a * dt * (low ? 18 : 58); while (c.sm[e > 0 ? 0 : 1] > 1) { c.sm[e > 0 ? 0 : 1]--; var g = .86 + M.random() * .1; puff(r[0] + (M.random() - .5) * .3, c.y + .16, r[1] + (M.random() - .5) * .3, c.vx * .22 - sin(c.h) * c.spin * 1.4 + (M.random() - .5) * 1.3, .5 + M.random() * .7, c.vz * .22 - cos(c.h) * c.spin * 1.4 + (M.random() - .5) * 1.3, .42 * c.sc, 2.5 * c.sc, 1.3 + M.random() * 1.3, g, g, g + .02, .24 + .26 * a); } });
	/* flames: a pop on each shift, a steady blue jet while boosting */
	if (c.pop || u.boost) [1, -1].forEach(function (e) { var p = wheelAt(c, K, e * .62, K.wz[1] - .98); if (c.pop) for (var n = 0; n < 3; n++) puff(p[0], c.y + .31, p[1], c.vx - sin(c.h) * (2 + n * 2), .2, c.vz - cos(c.h) * (2 + n * 2), .09, .8, .10 + n * .03, 1.6, .75, .25, .8); if (u.boost) puff(p[0], c.y + .31, p[1], c.vx - sin(c.h) * 7, 0, c.vz - cos(c.h) * 7, .14, -.35, .13, .45, .85, 1.9, .75); }); c.pop = 0;
}
function fxDraw(V, night) {
	if (FX.used) { gl.useProgram(FX.kp.P); gl.uniformMatrix4fv(FX.kp.V, false, V); gl.uniform1f(FX.kp.T, time); gl.uniform3f(FX.kp.E, cam.x, cam.y, cam.z); gl.bindVertexArray(FX.ka); gl.drawArrays(gl.TRIANGLES, 0, FX.used * 6); }
	var n = 0, D = FX.dat, k = night ? .30 : 1; FX.p.slice().sort(function (a, b) { return hyp(b.x - cam.x, b.z - cam.z) - hyp(a.x - cam.x, a.z - cam.z); }).forEach(function (p) { var f = p.t / p.l, q = p.r === p.b ? k : 1, o = n++ * 8; D[o] = p.x; D[o + 1] = p.y + p.s * .35; D[o + 2] = p.z; D[o + 3] = max(.02, p.s); D[o + 4] = p.r * q; D[o + 5] = p.b * q; D[o + 6] = p.bl * q; D[o + 7] = p.a * min(1, f * 9) * (1 - f) * (1 - f * .4); });
	if (n) { gl.useProgram(FX.sp.P); gl.uniformMatrix4fv(FX.sp.V, false, V); gl.uniform3f(FX.sp.E, cam.x, cam.y, cam.z); var s = sin(cam.yaw), c = cos(cam.yaw), t = sin(cam.pitch), h = cos(cam.pitch); gl.uniform3f(FX.sp.X, -c, 0, s); gl.uniform3f(FX.sp.Y, s * t, h, c * t); gl.bindVertexArray(FX.va); gl.bindBuffer(gl.ARRAY_BUFFER, FX.buf); gl.bufferSubData(gl.ARRAY_BUFFER, 0, D.subarray(0, n * 8)); gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, n); }
}

/* ---------- update ---------- */
function input() {
	var k = keys, i = { x: (k.ArrowRight || k.KeyD ? 1 : 0) - (k.ArrowLeft || k.KeyA ? 1 : 0), y: (k.ArrowUp || k.KeyW ? 1 : 0) - (k.ArrowDown || k.KeyS ? 1 : 0), run: k.ShiftLeft || k.ShiftRight || touch.run || touch.boost, brake: k.Space || touch.hand, jump: k.Space || touch.jump };
	if (joy.x || joy.y) { i.x = joy.x; i.y = joy.y; i.an = 1; } if (touch.left) i.x = -1; if (touch.right) i.x = 1; if (touch.gas) i.y = 1; if (touch.rev) i.y = -1; return i;
}
function enterExit() {
	if (me.in) { var c = car; if (abs(c.v) > 9) { toast('Slow down first'); return; } me.in = false; me.x = c.x + cos(c.h) * 2.2; me.z = c.z - sin(c.h) * 2.2; bump(me, .5, me.y); me.h = c.h; me.y = ground(me.x, me.z, c.y + 1); c.v = c.vx = c.vz = c.w = c.sl = c.spin = c.be = 0; car = null; cam.yaw = c.h; mode(); return; }
	var best = null, bd = 5; [own].concat(traffic).forEach(function (c) { if (!c) return; var d = hyp(c.x - me.x, c.z - me.z); if (d < bd) { bd = d; best = c; } }); if (!best) { toast('Walk up to a car, or call one from the phone'); return; }
	if (best !== own) { traffic.splice(traffic.indexOf(best), 1); best = Object.assign(mkCar('gold', best.x, best.z, best.h), { md: best.md, id: 'street' }); own = best; stars(1); toast('You borrowed a car. That is one star!'); }
	car = best; me.in = true; me.dance = 0; cam.free = 0; mode(); beep(90, 160, .3, 'sawtooth');
}
/* tyres, weight, gears. One small step of the player's car */
var GEAR = [.20, .31, .45, .61, .80, 1.03];
function tyre(x) { return sin(1.5 * M.atan(9 * x)); }
function phys(c, s, u, dt) {
	var sh = sin(c.h), ch = cos(c.h), vf = c.vx * sh + c.vz * ch, vl = c.vx * ch - c.vz * sh, sp = hyp(vf, vl), sg = vf < -.3 ? -1 : 1, av = max(abs(vf), 1.5), be = sp > 3 ? M.atan2(vl, av) : 0, top = s.top * u.k;
	/* gearbox */
	if (c.shift > 0) c.shift -= dt; else if (vf > top * GEAR[c.gear - 1] * .96 && c.gear < 6) { c.gear++; c.shift = .11; c.pop = 1; } else if (c.gear > 1 && vf < top * GEAR[c.gear - 2] * .74) c.gear--;
	var P = s.p * u.k * (u.boost ? 1.75 : 1), raw = u.gas ? P / max(vf, 13) * (c.shift > 0 ? .25 : 1) : 0, G = 9.8 * s.mu * u.road, Nr = clamp(.51 + c.ax * .012, .40, .66), cR = G * Nr, cF = G * (1 - Nr), dR = raw * (1 - s.awd), dF = min(raw * s.awd, cF * .36), spin = max(0, dR / cR - 1);
	if (spin > 0) dR = cR * .95; if (u.hand) { dR = u.gas ? cR * .30 : -cR * .55 * sg; spin = max(spin, .4); }
	/* the more a tyre pulls forward, the less it can hold sideways */
	var gR = cR * M.sqrt(1 - .62 * M.pow(min(1, abs(dR) / cR), 2)) * (spin > .15 ? .86 : 1), gF = cF; 
	/* a slide stays alive while you steer into it on the gas, and ends when you let go */
	var hold = u.gas && sp > 7 && abs(be) > .20 && u.st * be > 0 ? 1 : 0; c.dr += (hold - c.dr) * min(1, dt * (hold ? 9 : 3.2)); gR *= 1 - c.dr * (.40 - .10 * s.awd); if (u.hand) gR = cR * .40; if (u.foot) { gR *= .82; gF *= .88; }
	/* front wheels turn less at speed, and help you catch a slide */
	c.st += (u.st - c.st) * min(1, dt * (abs(u.st) > abs(c.st) ? 6.5 : 10)); var dm = min(.60, 34 / (sp * sp + 1) + .15 - sp * .0011 + abs(be) * .30), de = clamp(-c.st * dm * sg + (sp > 5 ? be * .78 : 0), -.85, .85); c.de = de;
	var a = 1.38, yF = gF * tyre(de - M.atan2(vl + a * c.w, av)), yR = gR * tyre(-M.atan2(vl - a * c.w, av)), ax = dR + dF * cos(de) - abs(yF) * sin(abs(de)) * .55 * sg;
	if (u.foot) ax -= G * 1.12 * sg; else if (!u.gas) ax -= (1.2 + sp * .03) * sg; if (u.rev) ax -= vf > -11 ? 8 : 0; if (u.gas && vf < -.3) ax += 14;
	ax -= s.p / (s.top * s.top * s.top) * vf * abs(vf) * (u.k > 1 ? .55 : 1); if (vf > top * u.lim) ax -= 13;
	var al = yF * cos(de) + yR - vl * 0.5 * c.dr, wd = a * (yF * cos(de) - yR) / 2.1; if (u.hand && sp > 6) wd -= c.st * 7 * max(0, 1 - abs(be) / 1.1); wd -= c.st * 1.6 * c.dr; if (!u.hand && u.st * be <= 0 && abs(be) > .10) wd += be * 11; if (!u.hand) wd += M.sign(be) * max(0, abs(be) - .80) * 26 - (abs(be) > .5 ? c.w * 1.6 : 0);
	c.w = (c.w + wd * dt) * M.exp(-1.1 * dt); c.vx += (ax * sh + al * ch) * dt; c.vz += (ax * ch - al * sh) * dt;
	/* parking speeds: roll without tyre slip */
	var q = clamp((sp - 2) / 4, 0, 1); if (q < 1) { var kw = vf * M.tan(-c.st * .60) / 2.76; c.w += (kw - c.w) * (1 - q) * min(1, dt * 16); vl *= 1 - (1 - q) * min(1, dt * 12); vf = c.vx * sh + c.vz * ch; if (!u.gas && !u.rev && abs(vf) < .35) vf = 0; c.vx = vf * sh + vl * ch; c.vz = vf * ch - vl * sh; }
	/* handbrake and gas together, standing still: burnout, steer for a donut */
	if (u.hand && u.gas && sp < 6) { c.vx *= 1 - min(1, dt * 5); c.vz *= 1 - min(1, dt * 5); c.w += (-c.st * 3.1 - c.w) * min(1, dt * 5); spin = 2; }
	c.h += c.w * dt; c.ax += (ax - c.ax) * min(1, dt * 7); c.al += (al - c.al) * min(1, dt * 7); c.v = c.vx * sin(c.h) + c.vz * cos(c.h); c.be = be; c.spin = spin;
	c.sl = clamp(max(sp > 5 ? (abs(be) - .13) * 3 : 0, u.gas ? spin * .8 : 0, u.hand && sp > 4 ? .7 : 0), 0, 1); c.lock = u.foot && sp > 9 ? .55 : 0;
	var rt = clamp(max(.16, abs(c.v) / (top * GEAR[c.gear - 1]) * .96, u.gas ? min(1, .3 + spin * .6 + abs(be) * .8) : 0), 0, 1); c.rpm += (rt - c.rpm) * min(1, dt * (c.shift > 0 ? 25 : 12));
	c.rf += c.v * dt / c.md.r; c.rr += (u.hand && !u.gas ? 0 : c.v + spin * 14) * dt / c.md.r;
}
function specs() { var s = CARS[car.id]; return s ? { top: s.top / 3.6, p: s.p, mu: s.mu, awd: s.awd || 0, off: s.off } : { top: 52, p: 95, mu: 1.3, awd: 0 }; }
function crash(p) { if (p > 6 && time - S.hitT > .5) { S.hitT = time; beep(140, 40, .25, 'square'); cam.shake = min(.5, p / 50); if (S.dr > 40) toast('Crash! Drift lost'); S.dr = S.drT = 0; } }
function drift(dt) {
	var c = car, sp = hyp(c.vx, c.vz), a = abs(c.be); if (a > .22 && sp > 7) { S.dr += a * sp * dt * 9; S.drT += dt; S.drE = .8; S.nos = min(1, S.nos + dt * .16); } else if (S.dr) { S.drE -= dt; if (S.drE <= 0) { var k = mult(), n = M.round(S.dr * k); if (n > 60) { earn(n / 4); save.drift = max(save.drift || 0, n); store(); toast('Drift ' + n.toLocaleString('en-IN') + '  ' + money(n / 4), n > 1200); beep(520, 1040, .25); } S.dr = S.drT = 0; } }
	S.nos = min(1, S.nos + dt * .012);
}
function mult() { return min(5, 1 + M.floor(S.drT / 2.2)); }
function drive(dt, i) {
	var c = car, s = specs(), fwd = i.an ? (i.y > .15 ? 1 : i.y < -.5 ? -1 : 0) : i.y, out = abs(c.x) > HALF + 8 || abs(c.z) > HALF + 8, on = slab(c.x, c.z), u = { gas: fwd > 0 ? 1 : 0, foot: fwd < 0 && c.v > .6, rev: fwd < 0 && c.v <= .6, hand: i.brake, st: i.x, boost: i.run && S.nos > .01 && fwd > 0, k: cheat.fast ? 1.35 : 1, road: s.off ? 1 : on ? .86 : out ? .74 : 1, lim: s.off ? 9 : on ? .55 : out ? .5 : 9 };
	if (u.boost) { S.nos = max(0, S.nos - dt * .30); } S.bo = u.boost; for (var sub = M.ceil(dt / .009), ss = 0; ss < sub; ss++) { phys(c, s, u, dt / sub); c.x += c.vx * dt / sub; c.z += c.vz * dt / sub; }
	/* walls push back on the end that touches, so the car glances off and turns */
	[1.25, -1.25].forEach(function (o) { var e = o * c.sc, q = { x: c.x + sin(c.h) * e, z: c.z + cos(c.h) * e }, ax = q.x, az = q.z, n = bump(q, 1.02 * c.sc, c.y); if (!n) return; c.x += q.x - ax; c.z += q.z - az; var into = -(c.vx * n[0] + c.vz * n[1]); if (into > 0) { c.vx = (c.vx + n[0] * into * 1.22) * .985; c.vz = (c.vz + n[1] * into * 1.22) * .985; c.w += M.sign(o) * (n[0] * cos(c.h) - n[1] * sin(c.h)) * min(into, 12) * .16; if (into > 4) for (var k = 0; k < 6; k++) puff(q.x - n[0], c.y + .5, q.z - n[1], n[0] * 3 + (M.random() - .5) * 7, 1.5 + M.random() * 3, n[1] * 3 + (M.random() - .5) * 7, .05, 0, .3 + M.random() * .2, 1.8, 1.1, .4, 1); crash(into); } });
	c.y += (ground(c.x, c.z, c.y) - c.y) * min(1, dt * 14);
	traffic.concat(cops, parked).forEach(function (o) { var dx = o.x - c.x, dz = o.z - c.z, l = hyp(dx, dz), r = 1.4 + 1.5 * c.sc; if (l > r || l < .01) return; dx /= l; dz /= l; var rel = c.vx * dx + c.vz * dz; o.x += dx * (r - l); o.z += dz * (r - l); if (rel > 3) { o.vx += dx * rel * .8; o.vz += dz * rel * .8; o.spin = (M.random() - .5) * rel * .16; o.wait = 1.6; c.vx -= dx * rel * .45; c.vz -= dz * rel * .45; c.w += (dx * cos(c.h) - dz * sin(c.h)) * -min(rel, 14) * .09; crash(rel); if (rel > 11 && !S.safe) { stars(1); S.safe = 3; } } });
	c.v = c.vx * sin(c.h) + c.vz * cos(c.h); carFx(c, dt, u); drift(dt); S.gas = u.gas;
	if (c.trial && time > c.trial) { c.trial = 0; c.id = 'gold'; c.md = MD.gold; toast('Test drive over. Buy it in the phone', true); }
	me.x = c.x; me.z = c.z; me.y = c.y;
}
/* eases one body from how it moved to how it should move now */
function motion(A, dt, sp, acc, turn, air, dance) {
	function to(k, v, q) { A[k] += (v - A[k]) * (1 - M.exp(-dt * q)); } to('mv', smooth(.05, .9, sp), 10); to('run', smooth(2.6, 5.2, sp), 7); to('lean', clamp(acc * .012, -.10, .13), 7); to('turn', clamp(turn * .35, -1, 1), 7); to('air', air ? 1 : 0, air ? 13 : 20); to('dn', dance ? 1 : 0, 5); if (dance) A.dk = dance; A.rise = air ? clamp(me.vy / 7, -1, 1) : 0; A.land += dt;
	if (sp > .05) A.ph += min(3, sp / max(.8, stride(A.run) * (.45 + .55 * A.mv))) * dt; A.rest = sp > .1 || air || dance ? 0 : A.rest + dt; var g = A.rest % 24 - 7; A.ges = smooth(0, .75, g) * smooth(3, 2.2, g); A.pk = smooth(.5, 1.3, A.rest); A.fold = smooth(6, 6.9, g) * smooth(15, 14.1, g); A.gt = sin(clamp(g - .9, 0, 1) * PI * 2); if (A.rest === 0) A.ges = 0;
}
function walk(dt, i) {
	var A = me.A, l = min(1, hyp(i.x, i.y)), go = l > .1, want = go ? (i.run ? 6.4 : 1.8) * (cheat.fast ? 2.6 : 1) * l : 0, was = me.sp, air = me.vy !== 0, th = me.h, sp; if (!air || cheat.jump) me.sp += (want - me.sp) * (1 - M.exp(-dt * (want > me.sp ? 5.5 : 8.5))); if (me.sp < .05 && !go) me.sp = 0; sp = me.sp;
	if (go) { me.dance = 0; var df = wrap(cam.yaw - M.atan2(i.x, i.y) - me.h); me.tr = me.tr || 0; me.tr += (clamp(df * 9, -9, 9) - me.tr) * (1 - M.exp(-dt * 16)); me.h += me.tr * dt; if (abs(df) > 1.9) me.sp = sp = min(sp, 1.6 + .4 * was); } else me.tr = (me.tr || 0) * M.exp(-dt * 14); if (!(cheat.jump && me.vy)) { me.x += sin(me.h) * sp * dt; me.z += cos(me.h) * sp * dt; }
	motion(A, dt, sp / (cheat.fast ? 1.9 : 1), (sp - was) / dt, me.tr || 0, air, me.dance);
	if (cheat.jump && me.y > ground(me.x, me.z, me.y) + .1) { me.x += sin(me.h) * 15 * dt; me.z += cos(me.h) * 15 * dt; }
	bump(me, .42, me.y); [own].concat(traffic, cops, parked).forEach(function (c) { if (!c || me.y > c.y + 1.2) return; var dx = me.x - c.x, dz = me.z - c.z, d = hyp(dx, dz), r = 1.7 * c.sc; if (d < r && d > .01) { me.x += dx / d * (r - d); me.z += dz / d * (r - d); } });
	var g = ground(me.x, me.z, me.y); if (i.jump && me.y <= g + .02 && !me.jl) { me.vy = cheat.jump ? 24 : 7.4; me.y += .03; beep(260, 520, .15); me.dance = 0; } me.jl = i.jump; me.vy -= 20 * dt; me.y += me.vy * dt; if (me.y <= g) { if (me.vy < -4) { A.land = 0; A.hit = clamp(-me.vy / 8, .5, 1.3); } me.y = g; me.vy = 0; }
}
function ai(c, dt) {
	if (c.wait > 0 && !c.cop) c.wait -= dt; c.x += c.vx * dt; c.z += c.vz * dt; c.vx *= M.exp(-3 * dt); c.vz *= M.exp(-3 * dt); c.h += c.spin * dt; c.spin *= M.exp(-3 * dt);
	var dp = hyp(me.x - c.x, me.z - c.z), t = c.stage ? c.b : c.a, want = c.top;
	if (c.cop) { if (dp < 30) { t = [me.x, me.z]; want = me.in ? max(9, abs(car.v) + 4) : 9; if (dp < (me.in ? 5 : 6)) want = 0; } else if (c.direct) { c.i = clamp(M.round((c.x + HALF) / P), 0, NB); c.j = clamp(M.round((c.z + HALF) / P), 0, NB); c.dir = best(c); leg(c); t = c.a; } c.direct = dp < 30; }
	else if (c.wait > 0) want = 0; else { var fx = sin(c.h), fz = cos(c.h); traffic.concat(own ? [own] : [], [me]).forEach(function (o) { if (o === c) return; var dx = o.x - c.x, dz = o.z - c.z, f = dx * fx + dz * fz, s = abs(dx * fz - dz * fx); if (f > 0 && f < 9 && s < 1.9) want = f < 5.5 ? 0 : min(want, 3); }); if (want === 0) { c.jam = (c.jam || 0) + dt; if (c.jam > 6 && dp > 40) { c.dead = 1; } } else c.jam = 0; }
	var dx = t[0] - c.x, dz = t[1] - c.z, d = hyp(dx, dz), a = wrap(M.atan2(dx, dz) - c.h); if (abs(a) > .5) want = min(want, c.cop ? 11 : 5.5); c.v += clamp(want - c.v, -30 * dt, 11 * dt); if (c.v > .3) c.h += clamp(a, -3.1 * dt, 3.1 * dt);
	c.roll += c.v * dt / .34; c.x += sin(c.h) * c.v * dt; c.z += cos(c.h) * c.v * dt; if (c.cop || c.wait > 0) { if (bump(c, 1.3, c.y) && c.cop) { c.stuck += dt; c.v *= .94; } else c.stuck = max(0, c.stuck - dt); } c.y += (ground(c.x, c.z, c.y) - c.y) * min(1, dt * 14);
	if (!c.direct && d < (c.stage ? 2.6 : 3)) { if (!c.stage) c.stage = 1; else { c.i += DIR[c.dir][0]; c.j += DIR[c.dir][1]; c.dir = c.cop ? best(c) : pick([0, 1, 2, 3].filter(function (k) { return k !== (c.dir + 2) % 4 && okDir(c.i, c.j, k); })); leg(c); } }
	function best(c) { var b = 0, bd = 1e9; for (var k = 0; k < 4; k++) if (okDir(c.i, c.j, k)) { var q = hyp(X(c.i + DIR[k][0]) - me.x, X(c.j + DIR[k][1]) - me.z); if (q < bd) { bd = q; b = k; } } return b; }
}
function update(dt) {
	time += dt; var i = input(); S.safe = max(0, S.safe - dt); if (me.in) drive(dt, i); else walk(dt, i); fxStep(dt);
	traffic.forEach(function (c) { ai(c, dt); }); traffic = traffic.filter(function (c) { return !c.dead; }); if (traffic.length < 20) spawnTraffic();
	/* police */
	if (S.stars && cops.length < min(5, S.stars + 0) && time - (S.cs || 0) > 2.2) { S.cs = time; spawnCop(); } if (!S.stars) { cops = cops.filter(function (c) { return hyp(c.x - me.x, c.z - me.z) < 45; }); }
	cops.forEach(function (c, n) { if (S.stars) ai(c, dt); cops.forEach(function (o, m) { if (m <= n) return; var dx = o.x - c.x, dz = o.z - c.z, l = hyp(dx, dz); if (l < 2.8 && l > .01) { o.x += dx / l * (2.8 - l); o.z += dz / l * (2.8 - l); } }); }); cops = cops.filter(function (c) { return c.stuck < 3 || hyp(c.x - me.x, c.z - me.z) < 25; });
	var close = 1e9; cops.forEach(function (c) { close = min(close, hyp(c.x - me.x, c.z - me.z)); });
	if (S.stars) { var slow = me.in ? abs(car.v) < 3 : true; if (close < 7 && slow) { S.bust += dt; if (S.bust > 2.6) { var f = M.round(save.cash * .2); earn(-f); toast('Caught! Fine paid: ' + money(f), true); beep(300, 80, .8, 'square'); S.stars = 0; cops = []; S.bust = 0; reset(); mode(); } } else S.bust = max(0, S.bust - dt * 1.5); if (close > 55) { S.cool += dt; if (S.cool > 9) { S.cool = 0; S.stars--; if (!S.stars) toast('You lost the police'); } } else S.cool = 0; } else S.bust = 0;
	/* people step out of the way */
	peds.forEach(function (p) { p.s = (p.s + p.sp * p.d * dt + 192) % 192; var k = M.floor(p.s / 48), f = p.s % 48 - 24, q = 24 - .9, a = [[f, -q], [q, f], [-f, q], [-q, -f]][k]; p.x = p.bx + a[0]; p.z = p.bz + a[1]; p.h += wrap([PI / 2, 0, -PI / 2, PI][k] + (p.d < 0 ? PI : 0) - p.h) * min(1, dt * 6); p.A.mv = 1; p.A.run = 0; p.A.air += ((p.hop ? 1 : 0) - p.A.air) * min(1, dt * 14); p.A.rise = 0; p.A.ph += dt * p.sp / (stride(0) * .93); if (me.in && abs(car.v) > 4 && hyp(p.x - me.x, p.z - me.z) < 5.5 && !p.hop) p.hop = .001; if (p.hop) { p.hop += dt; if (p.hop > .9) p.hop = 0; } var far = hyp(p.x - me.x, p.z - me.z); if (far > 150) { var b = pick(blocks.slice(1, 65)); var bd = hyp(b.x - me.x, b.z - me.z); if (bd > 60 && bd < 140) { p.bx = b.x; p.bz = b.z; } } });
	/* cash */
	cash.forEach(function (c) { if (c.life) { c.life -= dt; if (c.life <= 0) c.gone = 1; } if (hyp(c.x - me.x, c.z - me.z) < (me.in ? 2.7 : 1.5) && abs(me.y - c.y) < 2.4 && (!c.life || c.life < 11)) { var v = c.big ? 100 : 20; earn(v); beep(880, 1500, .12); float('+' + money(v)); if (c.life) c.gone = 1; else newCash(c); } }); cash = cash.filter(function (c) { return !c.gone; });
	if (cheat.trail && (me.sp > 1 || (car && abs(car.v) > 3)) && time - S.trailT > .22) { S.trailT = time; if (cash.length < 110) cash.push({ x: me.x - sin(car ? car.h : me.h) * 3 + M.random() - .5, z: me.z - cos(car ? car.h : me.h) * 3 + M.random() - .5, y: .5 + me.y, life: 12, big: false }); }
	/* job */
	job.t -= dt; if (hyp(job.p.x - me.x, job.p.z - me.z) < 6.5) { earn(job.pay); save.jobs++; store(); toast('Done! ' + money(job.pay) + ' earned', true); beep(520, 1040, .35); newJob(); } else if (job.t <= 0) { toast('Too late. Here is a new job'); newJob(); }
	/* camera */
	cam.free = max(0, cam.free - dt); if (me.in && !cam.free) { cam.yaw += wrap(car.h + clamp(car.be, -.9, .9) * .62 - cam.yaw) * min(1, dt * 4.6); if (S.bo) cam.shake = max(cam.shake || 0, .045); cam.pitch += (.2 - cam.pitch) * min(1, dt * 2); }
	if (AC) { var n = AC.currentTime; var R = me.in ? car.rpm : .15, on = me.in && !mute && !paused; eng.frequency.setTargetAtTime(38 + R * 172, n, .03); eng2.frequency.setTargetAtTime(19 + R * 86, n, .03); engF.frequency.setTargetAtTime(260 + R * 1500 + (S.gas ? 500 : 0), n, .04); engG.gain.setTargetAtTime(on ? .028 + R * .022 + (S.gas ? .014 : 0) : 0, n, .06); sqG.gain.setTargetAtTime(on && !slab(car.x, car.z) ? max(car.sl, car.lock) * .13 : 0, n, .05); sqF.frequency.setTargetAtTime(me.in ? 820 + abs(car.v) * 9 + 60 * sin(time * 23) : 800, n, .04); wiG.gain.setTargetAtTime(on ? min(.05, abs(car.v) * .0007) + (S.bo ? .07 : 0) : 0, n, .08); sir.frequency.setTargetAtTime(620 + 260 * sin(time * 5), n, .03); sirG.gain.setTargetAtTime(S.stars && !mute && close < 90 ? .018 * (1 - close / 95) : 0, n, .1); }
}
function float(s) { var e = document.createElement('span'); e.className = 'cg-float'; e.textContent = s; ui.hud.appendChild(e); setTimeout(function () { e.remove(); }, 800); }

/* ---------- drawing ---------- */
var pr, zp, sm, sfb, view, low = false, scale = 1, SZ = 1536;
function setupGL() {
	gl = cv.getContext('webgl2', { antialias: true, powerPreference: 'high-performance' }); if (!gl) throw new Error('webgl2');
	pr = prog(VS, FS, ['V', 'W', 'S', 'L', 'E', 'F', 'N', 'T', 'A', 'G', 'H', 'D', 'B', 'K', 'Q', 'T1', 'T2', 'T3', 'HL', 'J']); zp = prog(ZV, ZF, ['V', 'W', 'B', 'K', 'Q']);
	sm = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, sm); gl.texStorage2D(gl.TEXTURE_2D, 1, gl.DEPTH_COMPONENT24, SZ, SZ); [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE], [gl.TEXTURE_COMPARE_MODE, gl.COMPARE_REF_TO_TEXTURE], [gl.TEXTURE_COMPARE_FUNC, gl.LEQUAL]].forEach(function (p) { gl.texParameteri(gl.TEXTURE_2D, p[0], p[1]); });
	sfb = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, sfb); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, sm, 0); gl.drawBuffers([gl.NONE]); gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.enable(gl.DEPTH_TEST);
}
function put(u, m, w, sk) { var q = m.s || 1, k = sk ? 1 : 0; if (u.q !== q) gl.uniform1f(u.Q, u.q = q); if (u.k !== k) gl.uniform1f(u.K, u.k = k); if (sk) gl.uniformMatrix4fv(u.B, false, sk); gl.uniformMatrix4fv(u.W, false, w); gl.bindVertexArray(m.va); if (m.i) gl.drawElements(gl.TRIANGLES, m.i, m.t, 0); else gl.drawArrays(gl.TRIANGLES, 0, m.n); }
function tint(u, a, b, c) { if (!u.T1) return; gl.uniform3fv(u.T1, a); if (b) { gl.uniform3fv(u.T2, b); gl.uniform3fv(u.T3, c); } }
function about(p, m) { return mul(mul(TR(p[0], p[1], p[2]), m), TR(-p[0], -p[1], -p[2])); }
/* ---------- body motion ----------
   Joint curves follow human walking and running (hip, knee and foot angle over one stride).
   Feet are placed first and the knees are solved from them, so a planted foot stays planted. */
var BN = new Float32Array(304), RAD = PI / 180;
var GAIT = { wh: [31, 25, 14, 2, -10, -17, -7, 14, 30, 35], wk: [5, 16, 13, 6, 4, 11, 38, 62, 48, 18], wf: [20, 0, 0, 0, -7, -27, -56, -38, 0, 19], rh: [38, 22, 2, -17, -23, -10, 16, 42, 54, 50], rk: [22, 36, 31, 18, 27, 66, 100, 104, 78, 40], rf: [6, 0, 0, -30, -66, -78, -62, -32, -4, 9] };
function curve(a, p) { p = (p % 1 + 1) % 1 * 10; var i = M.floor(p), f = p - i, A = a[(i + 9) % 10], B = a[i % 10], C = a[(i + 1) % 10], D = a[(i + 2) % 10]; return (B + .5 * f * (C - A + f * (2 * A - 5 * B + 4 * C - D + f * (3 * (B - C) + D - A)))) * RAD; }
function mixc(a, b, p, r) { return r <= 0 ? curve(a, p) : r >= 1 ? curve(b, p) : curve(a, p) * (1 - r) + curve(b, p) * r; }
function smooth(a, b, x) { x = clamp((x - a) / (b - a), 0, 1); return x * x * (3 - 2 * x); }
function mixv(a, b, w) { return [a[0] + (b[0] - a[0]) * w, a[1] + (b[1] - a[1]) * w, a[2] + (b[2] - a[2]) * w]; }
function vcross(a, b) { return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]; }
function vunit(a) { var l = M.sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2]) || 1; return [a[0] / l, a[1] / l, a[2] / l]; }
function vsub(a, b) { return [a[0] - b[0], a[1] - b[1], a[2] - b[2]]; }
function vlen(a) { return M.sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2]); }
function onPoint(m, p) { return [m[0] * p[0] + m[4] * p[1] + m[8] * p[2] + m[12], m[1] * p[0] + m[5] * p[1] + m[9] * p[2] + m[13], m[2] * p[0] + m[6] * p[1] + m[10] * p[2] + m[14]]; }
function onDir(m, p) { return [m[0] * p[0] + m[4] * p[1] + m[8] * p[2], m[1] * p[0] + m[5] * p[1] + m[9] * p[2], m[2] * p[0] + m[6] * p[1] + m[10] * p[2]]; }
/* turn a limb from its rest direction to a new one, keeping the bend facing the pole */
function limb(j0, d0, p0, j1, d1, p1) {
	function fr(d, p) { var y = vunit(d), x = vunit(vcross(y, p)); return [x, y, vcross(x, y)]; } var a = fr(d0, p0), b = fr(d1, p1), o = new Float32Array(16);
	for (var c = 0; c < 3; c++) for (var r = 0; r < 3; r++) o[c * 4 + r] = b[0][r] * a[0][c] + b[1][r] * a[1][c] + b[2][r] * a[2][c];
	for (r = 0; r < 3; r++) o[12 + r] = j1[r] - (o[r] * j0[0] + o[4 + r] * j0[1] + o[8 + r] * j0[2]); o[15] = 1; return o;
}
/* two bone reach: returns the middle joint and the end that could be reached */
function reach(a, t, l1, l2, pole) {
	var d = vsub(t, a), D = clamp(vlen(d), abs(l1 - l2) + .02, (l1 + l2) * .9985), u = vunit(d), k = pole[0] * u[0] + pole[1] * u[1] + pole[2] * u[2], n = vunit([pole[0] - u[0] * k, pole[1] - u[1] * k, pole[2] - u[2] * k]), x = (l1 * l1 - l2 * l2 + D * D) / (2 * D), h = M.sqrt(max(0, l1 * l1 - x * x));
	return [[a[0] + u[0] * x + n[0] * h, a[1] + u[1] * x + n[1] * h, a[2] + u[2] * x + n[2] * h], [a[0] + u[0] * D, a[1] + u[1] * D, a[2] + u[2] * D]];
}
var RIG = { lion: { sh: [.215, 1.530, -.012], el: [.258, 1.259, -.024], wr: [.243, 1.005, .062], hip: [.1, .95, .02], kn: [.161, .5, -.012], an: [.177, .09, -.066], w: .088 }, man: { sh: [.225, 1.5, -.01], el: [.30, 1.215, -.035], wr: [.33, .97, .01], hip: [.1, .95, 0], kn: [.115, .52, .015], an: [.118, .09, -.02], w: .075 } }; RIG.woman = RIG.man;
/* ankle position under the hip for one leg at this point of the stride */
function legAt(p, r) { var h = mixc(GAIT.wh, GAIT.rh, p, r), k = mixc(GAIT.wk, GAIT.rk, p, r); return [.45 * sin(h) + .41 * sin(h - k), -(.45 * cos(h) + .41 * cos(h - k)), mixc(GAIT.wf, GAIT.rf, p, r)]; }
/* metres covered in one full stride, so that the feet do not slide */
function stride(r) { var a = .08, b = .36 - .12 * r; return (legAt(a, r)[0] - legAt(b, r)[0]) / (b - a); }
function sole(p) { var c = -.09 * cos(p), s = sin(p); return min(c - .070 * s, c + .185 * s); }
var STILL = { ph: 0, mv: 0, run: 0, lean: 0, turn: 0, air: 0, land: 9, hit: 0, dn: 0, dk: 1, s: 0, still: 1 }, GUARD = [anim(.31), anim(1.7)];
function anim(s) { return { ph: s || 0, mv: 0, run: 0, lean: 0, turn: 0, air: 0, land: 9, hit: 0, dn: 0, dk: 1, rest: 0, s: (s || 0) * 37 }; }
function pose(A, rig) {
	var R = RIG[rig], T = time + A.s, w = A.mv, r = A.run, C = cos(A.ph * 2 * PI), Z = sin(A.ph * 2 * PI), still = A.still ? 0 : 1, id = (1 - w) * (1 - A.dn) * (1 - A.air) * still, dn = A.dn, b = time * 1.95, s = sin(PI * b), i, e, n;
	var ld = A.land < 1 ? A.hit * (A.land / .11) * M.exp(1 - A.land / .11) : 0, breath = sin(T * 1.55), shift = (sin(T * .43) + .45 * sin(T * .97 + 1.3)) * .7;
	var LG = [legAt(A.ph, r), legAt(A.ph + .5, r)], lo = LG.map(function (q) { return q[1] + sole(q[2]); }), k = .02, sm = -k * M.log(M.exp(-lo[0] / k) + M.exp(-lo[1] / k)), hop = r * .030 * M.pow(max(0, -cos(A.ph * 4 * PI + .55)), 1.5), H = -max(sm, min(lo[0], lo[1]) - .012) + hop;
	/* dance steps */
	var off = [0, 0], up = [0, 0], fw = [0, 0], bx = 0, d1 = A.dk === 1; if (dn > .001) { if (d1) { for (n = 0; n < 2; n++) { var v = max(0, sin(PI * b + n * PI)); up[n] = .15 * M.pow(v, 1.4); fw[n] = .07 * v; } bx = -.045 * s; } else { var q = b / 4 % 1, g = function (a) { return smooth(a, a + .15, q); }, li = function (a) { return .055 * sin(PI * clamp((q - a) / .15, 0, 1)); }; off = [g(0) - g(.75), g(.25) - g(.5)].map(function (v) { return (v - .5) * .26; }); up = [li(0) + li(.75), li(.25) + li(.5)]; bx = (off[0] + off[1]) / 2; } }
	var beat = .5 + .5 * cos(2 * PI * b), D = -.014 * (1 - w), dy = w * (H - .95) * (1 - A.air); D = (D + dy) * (1 - dn) + dn * (-.045 - .045 * beat) - .19 * ld;
	var px = (Z * .024 * (1 - r * .6) * w + shift * .022 * id) * (1 - dn) + bx * dn, pyaw = -C * (.085 + .05 * r) * w * (1 - A.air) + dn * (d1 ? .10 * sin(PI * b / 2) : .13 * s), prol = Z * (.055 - .02 * r) * w + shift * .030 * id + dn * s * (d1 ? -.07 : .08), lean = A.lean + (.035 + .15 * r) * w + .30 * ld + A.air * .08;
	var pel = mul(TR(px, D, 0), about([0, .97, 0], mul(TR(0, 0, 0, pyaw), mul(RZ(prol - A.turn * (.03 + .07 * r)), RX(lean * .45 + .02 * w * cos(A.ph * 4 * PI))))));
	var cyaw = -pyaw + C * (.10 + .09 * r) * w * (1 - A.air) + dn * (d1 ? -.06 : -.10) * s, crol = -prol * 1.15 - Z * .012 * w + dn * s * (d1 ? .16 : .05), cpit = lean * .55 + id * .012 * breath - .02 * id + dn * .05 * beat;
	var ch = mul(pel, about([0, 1.08, -.01], mul(TR(0, 0, 0, cyaw), mul(RZ(crol), RX(cpit)))));
	var look = id * (.30 * smooth(-.2, .8, sin(T * .37)) - .26 * smooth(.1, .9, sin(T * .29 + 2.4)) + .05 * sin(T * .8)), ges = still * (1 - w) * (1 - dn) * (A.ges || 0), fold = still * id * (A.fold || 0), pk = id * (A.pk || 0) * (1 - fold) * (1 - ld);
	var hd = mul(ch, about([0, 1.56, -.01], mul(TR(0, 0, 0, (-(pyaw + cyaw) * .85 + look + A.turn * .13 * w) * (1 - ges)), mul(RZ(-(prol + crol) * .7 + dn * s * .07 + id * .02 * sin(T * .51)), RX(-lean * .72 + .018 * w * cos(A.ph * 4 * PI + .8) + id * .02 * sin(T * .7) + dn * .10 * beat + ges * .07)))));
	function set(i, m) { BN.set(m, i * 16); } set(0, ch); set(1, hd); set(12, pel);
	if (rig === 'lion') {
		var ty = id * (.16 * sin(T * .9) + .10 * sin(T * 1.7 + .6)) + w * (.20 + .08 * r) * sin(A.ph * 2 * PI - .5) - A.turn * .16 * w + dn * .34 * sin(PI * b - .4), tp = .05 * id * sin(T * .6) + w * (.16 + .55 * r) + A.air * .65 - ld * .25 + dn * .18, tl = function (k) { return id * (.20 * sin(T * .9 - k) + .10 * sin(T * 1.7 + .6 - k)) + w * (.20 + .08 * r) * sin(A.ph * 2 * PI - .5 - k) - A.turn * .12 * w + dn * .34 * sin(PI * b - .4 - k); };
		var t1 = mul(pel, about([0, .985, -.10], mul(RZ(ty), RX(tp - lean * .45)))), t2 = mul(t1, about([0, .80, -.124], mul(RZ(tl(.8)), RX(.08 * w + .22 * r * w + .25 * A.air + id * .06 * sin(T * .7 - .6))))), t3 = mul(t2, about([0, .58, -.163], mul(RZ(tl(1.6) * 1.2), RX(-.10 * w - .25 * r * w + .20 * A.air + id * .08 * sin(T * .7 - 1.3)))));
		set(16, t1); set(17, t2); set(18, t3);
	}
	set(15, mul(hd, about([0, 1.86, -.03], mul(RZ(A.turn * .10 * w - Z * .035 * w - dn * s * .06), RX(.10 * w + .20 * r * w + .05 * w * cos(A.ph * 4 * PI - .9) + lean * .3 + A.air * .15 - ld * .15 + dn * .05 * beat + id * .012 * sin(T * .9))))));
	for (n = 0; n < 2; n++) {
		e = n ? -1 : 1; var hip0 = [e * R.hip[0], R.hip[1], R.hip[2]], kn0 = [e * R.kn[0], R.kn[1], R.kn[2]], an0 = [e * R.an[0], R.an[1], R.an[2]], L = LG[n], hip = onPoint(pel, hip0), l1 = vlen(vsub(kn0, hip0)), l2 = vlen(vsub(an0, kn0));
		/* foot: standing, stepping, dancing or in the air */
		var ft = mixv(an0, [e * R.w * (1 - .35 * r) + px * .3, .95 + (H - .95) + L[1], L[0]], w), pit = L[2] * w; ft[1] = max(ft[1], w > .98 ? 0 : .09 - .03 * w);
		if (dn > .001) { ft = mixv(ft, [an0[0] * (d1 ? .95 : .72) + off[n], .09 + up[n], an0[2] + fw[n]], dn); pit = pit * (1 - dn) - dn * up[n] * 1.6; }
		if (A.air > .001) { ft = mixv(ft, n ? [e * .10, .30 - .06 * A.rise, -.30] : [e * .11, .36 + .08 * A.rise, .20], A.air); pit = pit * (1 - A.air) + A.air * (n ? -.75 : -.22); }
		var yawF = e * (.16 - .10 * w) * (1 - r), pole = vunit([e * .12 + sin(pyaw) * .5, 0, 1]), K = reach(hip, ft, l1, l2, pole);
		set(6 + n * 2, limb(hip0, vsub(kn0, hip0), [0, 0, 1], hip, vsub(K[0], hip), pole)); set(7 + n * 2, limb(kn0, vsub(an0, kn0), [0, 0, 1], K[0], vsub(K[1], K[0]), pole));
		var fm = mul(TR(K[1][0], K[1][1], K[1][2], -yawF * 0 + pyaw * .3), RX(-pit)); set(10 + n, mul(fm, TR(-an0[0], -an0[1], -an0[2])));
		/* arm: swings against the leg on the same side, the forearm follows a little later */
		var sh0 = [e * R.sh[0], R.sh[1], R.sh[2]], el0 = [e * R.el[0], R.el[1], R.el[2]], wr0 = [e * R.wr[0], R.wr[1], R.wr[2]], ap = A.ph * 2 * PI + n * PI, sw = -cos(ap - .18), amp = (.36 + .30 * r) * w;
		var sa = (sw * amp + (-.13 - .06 * r) * w + id * (.03 + .018 * sin(T * 1.55 + 1 + n)) - ld * .35) * (1 - A.air) + A.air * (n ? .55 : -.25), ea = (.16 + .16 * w + 1.12 * r * w + (.20 + .28 * r) * w * -cos(ap - .75) + id * (.05 + .02 * sin(T * .7 + n * 2))) * (1 - A.air) + A.air * .95, out = e * (.02 + .30 * A.air - .05 * w * (1 - r) + .10 * ld + .012 * breath * id);
		var sm_ = mul(RZ(out), RX(-sa)), elb = onDir(sm_, vsub(el0, sh0)), fo = onDir(mul(sm_, mul(TR(0, 0, 0, -e * .30 * r * w), RX(-ea))), vsub(wr0, el0)), ps = onPoint(ch, [sh0[0], sh0[1] + .006 * breath * id, sh0[2]]), wt = onPoint(ch, [sh0[0] + elb[0] + fo[0], sh0[1] + elb[1] + fo[1], sh0[2] + elb[2] + fo[2]]), pw = onDir(ch, onDir(sm_, [e * .10, 0, -1])), hr = [0, 0, (.10 + .12 * w) * -cos(ap - 1.3) * w];
		if (dn > .001) { var tq = 2 * PI * b, tg = d1 ? [bx + e * (.43 + .03 * sin(tq)), 1.90 + D + .055 * sin(tq + n * PI), .10] : [bx + e * (.25 + .04 * sin(tq + n)), 1.24 + D + .10 * sin(PI * b + n * PI), .30 + .07 * cos(PI * b + n * PI)]; if (!d1 && n && q >= 0) tg = mixv(tg, [bx - .36, 1.88 + D + .05 * sin(tq), .16], smooth(.05, .2, b / 16 % 1) * smooth(.5, .4, b / 16 % 1)); wt = mixv(wt, tg, dn); pw = vunit(mixv(pw, d1 ? [e * 1, -.35, .05] : [e * .75, -.65, -.45], dn)); hr = [0, 0, hr[2] * (1 - dn) + dn * .28 * sin(tq + .6)]; }
		if (rig === 'lion' && pk > .001) { wt = mixv(wt, onPoint(mul(ch, about([0, 1.08, -.01], RZ(-crol * .6))), [e * .226, 1.000, .056]), pk); pw = vunit(mixv(pw, onDir(ch, [e * .75, 0, -.7]), pk)); }
		if (rig === 'lion' && fold > .001) { wt = mixv(wt, onPoint(ch, n ? [.030, 1.262, .182] : [-.050, 1.338, .222]), fold); wt[2] += .08 * sin(fold * PI); pw = vunit(mixv(pw, onDir(ch, [e * .95, -.65, .05]), fold)); }
		if (ges > .001 && n) { wt = mixv(wt, onPoint(hd, [-.195, 1.705 + .010 * (A.gt || 0), .235]), ges); wt[2] += sin(ges * PI) * .10; pw = vunit(mixv(pw, [-.30, -1, .12], ges)); }
		var a1 = vlen(vsub(el0, sh0)), a2 = vlen(vsub(wr0, el0)), J = reach(ps, wt, a1, a2, pw), fore = limb(el0, vsub(wr0, el0), [0, 0, -1], J[0], vsub(J[1], J[0]), pw); set(2 + n * 2, limb(sh0, vsub(el0, sh0), [0, 0, -1], ps, vsub(J[0], ps), pw)); set(3 + n * 2, fore);
		set(13 + n, mul(fore, about(wr0, mul(RX(-hr[2] - (n ? ges * .25 : 0) + pk * .10), RZ(e * dn * (d1 ? .30 : .1) * sin(2 * PI * b) - e * (.50 * pk + .60 * fold))))));
	} return BN;
}
/* ankles, wrists, hips and loose hair are added to the older skin data when the models load */
function rejoin(b, p, e, lion) {
	var P = new Int16Array(b.slice(p, p + e.v * 8)), c = p + e.v * 12, B = new Uint8Array(b, c + e.v * 4, e.v * 4), Cm = new Uint8Array(b, c, e.v * 4), wy = lion ? 1.005 : .97;
	for (var i = 0; i < e.v; i++) { var x = abs(P[i * 4]) / 32767 * e.s, y = P[i * 4 + 1] / 32767 * e.s, z = P[i * 4 + 2] / 32767 * e.s, o = i * 4, a = B[o], q = B[o + 1], w;
		if ((a === 7 || a === 9) && y < .17) { B[o + 1] = a; B[o] = a === 7 ? 10 : 11; B[o + 2] = 255 * smooth(.16, .08, y); }
		else if ((a === 3 || a === 5) && y < wy + .04) { B[o + 1] = a; B[o] = a === 3 ? 13 : 14; B[o + 2] = 255 * smooth(wy + .03, wy - .03, y); }
		else if (a >= 6 && a <= 9 && q === 0) B[o + 1] = 12;
		else if (a === 0 && q === 0 && y < 1.34) { B[o] = 12; B[o + 2] = 255 * smooth(1.32, 1.06, y); }
		else if (lion && a === 1 && Cm[o + 3] === 12 && z < -.05 && y < 1.86) { w = smooth(1.86, 1.5, y) * smooth(-.05, -.14, z); if (y > 1.64 || w > .5) { B[o] = 15; B[o + 1] = 1; B[o + 2] = 255 * w; } } }
}
function drawPerson(u, md, x, y, z, h, A, far) {
	var ph = A.ph * 2 * PI, amp = A.mv * (.4 + .4 * A.run), tilt = 0, dance = A.dn > .5 ? A.dk : 0;
	if (R3) { var sc = md.m === 'lion' ? 1 : md.m === 'man' ? .96 : .90; tint(u, md.t1, md.t2, md.t3); put(u, R3[md.m + (far ? '_l' : '')], TR(x, y, z, h, sc), pose(A, md.m)); return; }
	var b = mul(TR(x, y, z, h), RX(tilt || 0)), a = sin(ph) * amp, la = a, ra = -a, sway = 0; if (dance) { var q = time * 7; la = -2.2 + sin(q) * .7; ra = dance > 1 ? .5 * sin(q * 2) : -2.2 - sin(q) * .7; a = sin(q) * .45; sway = sin(q) * .16; b = mul(TR(x, y + abs(sin(q)) * .1, z, h + (dance > 1 ? time * 3 : sin(q / 2) * .5)), RZ(sway)); }
	put(u, md.torso, b); [[-1, la], [1, ra]].forEach(function (e) { put(u, md.arm, mul(mul(b, TR(e[0] * md.sh, md.sy, 0)), mul(RZ(e[0] * .07), RX(e[1])))); put(u, md.leg, mul(mul(b, TR(e[0] * md.hip, md.hy, 0)), RX(-e[1] * (dance ? .2 : 1)))); });
}
function drawCar(u, c, full, sh) {
	var b0 = TR(c.x, c.y, c.z, c.h, c.sc), b = b0, md = c.md, roll = c.roll || 0, st = full ? c.de : (c.st || 0) * -.4; if (full) b = mul(b0, mul(TR(0, .012 * clamp(abs(c.al) / 15, 0, 1), 0), mul(RX(clamp(c.ax * -.0030, -.035, .045)), RZ(clamp(c.al * -.0042, -.075, .075) * (KIND[md.kind].tall || 1)))));
	if (R3) { var kd = R3[md.kind] ? md.kind : KIND[md.kind].base, K = KIND[kd], wh = K.wh || kd, ws = K.wh ? K.r / K.wr : 1, far = sh || low && !full || hyp(c.x - cam.x, c.z - cam.z) > 34; tint(u, md.tint); put(u, R3[kd + (far ? '_l' : '')], b); if (md.police) put(u, MD.bar, b); if (hyp(c.x - cam.x, c.z - cam.z) > 130) return; [-1, 1].forEach(function (e) { K.wz.forEach(function (z, i) { put(u, R3[wh + (far ? K.wh ? '_l' : '_wl' : K.wh ? '' : '_w')], mul(b0, mul(TR(e * K.x, K.r, z, (i ? 0 : st) + (e < 0 ? PI : 0), ws), RX(e * (full ? i ? c.rr : c.rf : roll))))); }); }); return; }
	put(u, md.body, b); var s2 = st; if (full) roll = c.rr; [[-.93, 1.42], [.93, 1.42], [-.93, -1.38], [.93, -1.38]].forEach(function (w) { put(u, md.wheel, mul(b, mul(TR(w[0], md.r, w[1], w[1] > 0 ? s2 : 0), RX(roll)))); });
}
function things(u, sh) {
	var R = sh ? 75 : 240, G = !sh && pr.G; function vis(o, r) { var dx = o.x - cam.x, dz = o.z - cam.z, d = hyp(dx, dz); return d < R && (sh ? d < 45 : d < 12 || (dx * sin(cam.yaw) + dz * cos(cam.yaw)) / d > .25); }
	if (!me.in) { if (G && cheat.gold) gl.uniform1f(pr.G, 1); drawPerson(u, MD.lion, me.x, me.y, me.z, me.h, me.A, sh || low); if (G) gl.uniform1f(pr.G, 0); }
	if (own) { if (G && cheat.goldcar) gl.uniform1f(pr.G, 1); drawCar(u, own, true, sh); if (G) gl.uniform1f(pr.G, 0); } traffic.concat(cops, parked).forEach(function (c) { if (vis(c)) drawCar(u, c, false, sh); }); [-8.5, 8.5].forEach(function (e) { var g = { x: X(3) + P / 2 + e, z: X(4) + P / 2 - 2 }; if (!vis(g) || hyp(g.x - cam.x, g.z - cam.z) > 160) return; if (G) gl.uniform1f(pr.G, 1); drawPerson(u, MD.lion, g.x, 1.7, g.z, 0, STILL, sh || low || hyp(g.x - cam.x, g.z - cam.z) > 8); if (G) gl.uniform1f(pr.G, 0); }); [-3.4, 3.4].forEach(function (e) { var g = { x: X(3) + P / 2 + e, z: X(4) + P / 2 - 2.6 }; if (vis(g) && hyp(g.x - cam.x, g.z - cam.z) < 90) drawPerson(u, MD.guard, g.x, .24, g.z, 0, GUARD[e > 0 ? 1 : 0], sh || hyp(g.x - cam.x, g.z - cam.z) > 22); });
	peds.forEach(function (p) { if (hyp(p.x - me.x, p.z - me.z) > 90 || !vis(p)) return; var h = p.hop ? sin(p.hop / .9 * PI) : 0, d = blocksIn(p); drawPerson(u, p.md, p.x + d[0] * h * 2.6, .2 + h * .9, p.z + d[1] * h * 2.6, p.h, p.A, sh || low || hyp(p.x - cam.x, p.z - cam.z) > 22); }); if (!sh) cash.forEach(function (c) { if (vis(c) && hyp(c.x - cam.x, c.z - cam.z) < 130) put(u, MD.cash, TR(c.x, c.y + sin(time * 3 + c.x) * .12, c.z, time * 2.4 + c.z, c.big ? 1.7 : 1.1)); });
}
function blocksIn(p) { var x = p.bx - p.x, z = p.bz - p.z; return abs(x) > abs(z) ? [M.sign(x), 0] : [0, M.sign(z)]; }
function draw() {
	var w = root.clientWidth, h = root.clientHeight, dp = min(window.devicePixelRatio || 1, 1.6) * scale, W = M.round(w * dp), H = M.round(h * dp); if (cv.width !== W || cv.height !== H) { cv.width = W; cv.height = H; }
	/* camera, pulled in when a wall is behind it */
	var tx = me.x, ty = me.y + (me.in ? 1.5 * car.sc : 1.75), tz = me.z, D = me.in ? (8 + min(1.4, abs(car.v) * .03) + clamp(car.ax * .05, -.4, .5)) * (.45 + .55 * car.sc) : 5.2; if (w < h) D *= 1.25; var fx = sin(cam.yaw) * cos(cam.pitch), fz = cos(cam.yaw) * cos(cam.pitch), fy = -sin(cam.pitch), d = D;
	for (var s = 1; s <= 14; s++) { var q = D * s / 14, X1 = tx - fx * q, Y1 = ty - fy * q, Z1 = tz - fz * q; if (near(X1, Z1).some(function (b) { return b.h > Y1 - .2 && b.b - b.a > 1 && b.d - b.c > .9 && X1 > b.a - .3 && X1 < b.b + .3 && Z1 > b.c - .3 && Z1 < b.d + .3; })) { d = max(1.2, q - D / 14); break; } } cam.d += (d - cam.d) * (d < cam.d ? .5 : .06); cam.shake = (cam.shake || 0) * .88; var k = cam.shake;
	cam.x = tx - fx * cam.d + (M.random() - .5) * k; cam.y = max(.5, ty - fy * cam.d + .25 + (M.random() - .5) * k); cam.z = tz - fz * cam.d;
	var night = cheat.night ? 1 : 0, L = [.50, .70, .51], F = night ? [.055, .075, .15] : [.78, .88, .93], V = mul(persp(w < h ? 1.25 : 1.02 + (cam.fov = (cam.fov || 0) + ((me.in ? min(.20, abs(car.v) * .0030) + (S.bo ? .13 : 0) : 0) - (cam.fov || 0)) * .09), w / h, .25, 1500), look([cam.x, cam.y, cam.z], [tx + fx * 2, ty + fy * 2 + .3, tz + fz * 2]));
	var cx = M.round(me.x / 2) * 2 + sin(cam.yaw) * 22, cz = M.round(me.z / 2) * 2 + cos(cam.yaw) * 22, SV = mul(ortho(62, 1, 260), look([cx + L[0] * 130, L[1] * 130, cz + L[2] * 130], [cx, 0, cz]));
	if (!low) { gl.bindFramebuffer(gl.FRAMEBUFFER, sfb); gl.viewport(0, 0, SZ, SZ); gl.clear(gl.DEPTH_BUFFER_BIT); gl.useProgram(zp.P); gl.uniformMatrix4fv(zp.V, false, SV); var I = TR(0, 0, 0); blocks.forEach(function (b) { if (!b.far && hyp(b.x - cx, b.z - cz) < 120) put(zp, b.m, I); }); things(zp, true); gl.bindFramebuffer(gl.FRAMEBUFFER, null); }
	gl.viewport(0, 0, W, H); gl.clearColor(F[0], F[1], F[2], 1); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT); gl.useProgram(pr.P); gl.uniformMatrix4fv(pr.V, false, V); gl.uniformMatrix4fv(pr.S, false, SV); gl.uniform3fv(pr.L, L); gl.uniform3f(pr.E, cam.x, cam.y, cam.z); gl.uniform3fv(pr.F, F); gl.uniform1f(pr.N, night); gl.uniform1i(pr.J, 3); gl.uniform4f(pr.HL, car ? car.x + sin(car.h) * 2.1 : 0, car ? car.z + cos(car.h) * 2.1 : 0, car ? sin(car.h) : 0, car ? cos(car.h) : 0); gl.uniform1f(pr.T, time); gl.uniform1f(pr.A, 1); gl.uniform1f(pr.G, 0); gl.uniform1f(pr.H, low ? 0 : 1); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, sm); gl.uniform1i(pr.D, 0);
	var O = TR(0, 0, 0), sy = sin(cam.yaw), cy = cos(cam.yaw), far = low ? 230 : 380; blocks.forEach(function (b) { var dx = b.x - cam.x, dz = b.z - cam.z; if (b.far || b.long || (hyp(dx, dz) < far && dx * sy + dz * cy > -46)) put(pr, b.m, O); });
	things(pr); put(pr, MD.sky, TR(cam.x, 0, cam.z));
	gl.enable(gl.BLEND); gl.blendFuncSeparate(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA, gl.ZERO, gl.ONE); gl.depthMask(false); if (low) { gl.uniform1f(pr.A, .35); traffic.concat(cops, own ? [own] : []).forEach(function (c) { put(pr, MD.disc, TR(c.x, c.y + .06, c.z, 0, 1.7 * c.sc)); }); if (!me.in) put(pr, MD.disc, TR(me.x, ground(me.x, me.z, me.y) + .06, me.z, 0, .5)); } gl.uniform1f(pr.A, .3 + .1 * sin(time * 4)); put(pr, MD.beam, TR(job.p.x, 0, job.p.z)); fxDraw(V, night); gl.depthMask(true); gl.disable(gl.BLEND);
	hud();
}

/* ---------- screen parts ---------- */
var hudT = 0;
function hud() {
	if (time - hudT < .08 && !paused) return; hudT = time; ui.cash.textContent = money(save.cash); ui.stars.textContent = '★'.repeat(S.stars) + '☆'.repeat(5 - S.stars); ui.stars.classList.toggle('hot', S.stars > 0); ui.job.textContent = job.text; ui.jobt.textContent = M.max(0, M.ceil(job.t)) + ' s, ' + money(job.pay) + ', ' + M.round(hyp(job.p.x - me.x, job.p.z - me.z)) + ' m'; ui.speed.textContent = me.in ? M.round(hyp(car.vx, car.vz) * 3.6) + ' km/h' : ''; ui.dash.hidden = !me.in; if (me.in) { ui.gear.textContent = car.v < -.5 ? 'R' : car.gear; ui.rpm.style.width = car.rpm * 100 + '%'; ui.rpm.className = car.rpm > .9 ? 'red' : ''; ui.nos.style.width = S.nos * 100 + '%'; } var dp = me.in && S.dr > 25; ui.drift.classList.toggle('on', !!dp); if (dp) { ui.drift.firstChild.textContent = M.round(S.dr).toLocaleString('en-IN'); ui.drift.lastChild.textContent = 'Drift x' + mult(); } ui.bust.style.width = clamp(S.bust / 2.6, 0, 1) * 100 + '%'; ui.bust.parentNode.style.visibility = S.bust > .1 ? 'visible' : 'hidden';
	var c = ui.map.getContext('2d'), R = 66, z = .62; c.setTransform(1, 0, 0, 1, 0, 0); c.clearRect(0, 0, 132, 132); c.save(); c.beginPath(); c.arc(R, R, R - 2, 0, 7); c.clip(); c.fillStyle = '#7dbb74'; c.fillRect(0, 0, 132, 132); c.translate(R, R); c.rotate(cam.yaw + PI); c.scale(z, z); c.translate(-me.x, -me.z);
	c.fillStyle = '#5a5f70'; c.fillRect(-HALF - 7, -HALF - 7, HALF * 2 + 14, HALF * 2 + 14); c.fillStyle = '#d5d7df'; for (var i = 0; i < NB; i++) for (var j = 0; j < NB; j++) { var bx = X(i) + 7, bz = X(j) + 7; if (abs(bx + 25 - me.x) < 140 && abs(bz + 25 - me.z) < 140) { var sp = special[i + ',' + j]; c.fillStyle = sp ? { mansion: '#ffc425', park: '#5cab5a', police: '#6b86d6' }[sp[0]] || '#e9a98f' : '#d5d7df'; c.fillRect(bx, bz, 50, 50); } }
	cash.forEach(function (o) { if (hyp(o.x - me.x, o.z - me.z) < 110) { c.fillStyle = '#1e8a5a'; c.fillRect(o.x - 2, o.z - 2, 4, 4); } }); if (own && !me.in) { c.fillStyle = '#17307a'; c.fillRect(own.x - 5, own.z - 5, 10, 10); } c.fillStyle = time % .5 < .25 ? '#ff2b1f' : '#2a62ff'; cops.forEach(function (o) { c.beginPath(); c.arc(o.x, o.z, 6, 0, 7); c.fill(); });
	var dx = job.p.x - me.x, dz = job.p.z - me.z, l = hyp(dx, dz), f = min(1, 88 / l); c.fillStyle = '#d8261c'; c.beginPath(); c.arc(me.x + dx * f, me.z + dz * f, 9, 0, 7); c.fill(); c.strokeStyle = '#fff'; c.lineWidth = 3; c.stroke(); c.restore();
	c.save(); c.translate(R, R); c.rotate(cam.yaw - (me.in ? car.h : me.h)); c.fillStyle = '#1a1d2e'; c.beginPath(); c.moveTo(0, -9); c.lineTo(6.5, 7); c.lineTo(0, 3); c.lineTo(-6.5, 7); c.fill(); c.restore(); c.strokeStyle = '#1a1d2e'; c.lineWidth = 4; c.beginPath(); c.arc(R, R, R - 2, 0, 7); c.stroke();
	var n = !me.in && [own].concat(traffic).some(function (o) { return o && hyp(o.x - me.x, o.z - me.z) < 5; }); ui.enter.textContent = me.in ? 'Get out' : 'Drive'; ui.enter.classList.toggle('lit', !!n);
}
function mode() { root.classList.toggle('driving', me.in); ['left', 'right', 'gas', 'rev', 'run', 'jump', 'hand', 'boost'].forEach(function (k) { touch[k] = 0; }); S.dr = S.drT = 0; S.bo = 0; joy.x = joy.y = 0; }
function phone(on) { ui.phone.hidden = !on; paused = on; if (on) { keys = {}; tab('cars'); } else root.focus(); }
function tab(t) {
	ui.tabs.forEach(function (b) { b.classList.toggle('on', b.dataset.t === t); }); var b = ui.pbody; b.textContent = '';
	function row(name, note, label, fn, off, fn2) { var d = document.createElement('div'); d.className = 'cg-row' + (fn2 ? ' two' : ''); var s = document.createElement('span'), n = document.createElement('small'), g = document.createElement('button'); s.textContent = name; n.textContent = note; s.appendChild(n); g.type = 'button'; g.textContent = label; g.disabled = !!off; g.onclick = fn; d.append(s, g); if (fn2) { var t2 = document.createElement('button'); t2.type = 'button'; t2.className = 'try'; t2.textContent = 'Try'; t2.setAttribute('aria-label', 'Test drive ' + name); t2.onclick = fn2; d.insertBefore(t2, g); } b.appendChild(d); }
	if (t === 'cars') Object.keys(CARS).forEach(function (k) { var c = CARS[k], has = owns(k); row(c.n, c.top + ' km/h top, 0 to 100 in ' + c.z.toFixed(1) + ' s', has ? 'Call' : 'Buy ' + money(c.cost), function () { if (!has) { if (save.cash < c.cost) { toast('Earn ' + money(c.cost - save.cash) + ' more first'); return; } earn(-c.cost); save.cars.push(k); store(); beep(520, 1040, .3); } call(k); phone(false); }, false, has ? null : function () { call(k); own.trial = time + 60; phone(false); toast(c.n + ': one minute test drive', true); }); b.lastChild.firstChild.style.cssText = 'padding-left:9px;border-left:7px solid ' + c.col; });
	if (t === 'dial') { var out = document.createElement('output'), g = document.createElement('div'), ty = ''; out.className = 'cg-dial'; g.className = 'cg-keys'; ['1', '2', '3', '4', '5', '6', '7', '8', '9', 'Clear', '0', 'Dial'].forEach(function (k) { var q = document.createElement('button'); q.type = 'button'; q.textContent = k; if (k === 'Dial') q.className = 'go'; q.onclick = function () { if (k === 'Clear') ty = ''; else if (k === 'Dial') { if (code(ty)) phone(false); ty = ''; } else ty = (ty + k).slice(0, 6); out.textContent = ty; beep(500 + (+k || 0) * 60, 500 + (+k || 0) * 60, .07); }; g.appendChild(q); }); var p = document.createElement('p'); p.textContent = 'Try 110, 120, 121, 130, 311, 31, 1, 2, 87245 or 782883.'; b.append(out, g, p); }
	if (t === 'set') { row('Time of day', cheat.night ? 'Night' : 'Day', cheat.night ? 'Make it day' : 'Make it night', function () { cheat.night = !cheat.night; tab('set'); }); row('Sound', mute ? 'Off' : 'On', mute ? 'Turn on' : 'Turn off', function () { mute = !mute; tab('set'); }); row('Graphics', low ? 'Light, for slower phones' : 'Full, with shadows', low ? 'Use full' : 'Use light', function () { low = !low; auto = false; tab('set'); }); row('Go home', 'Back to the mansion', 'Go', function () { S.stars = 0; cops = []; reset(); mode(); phone(false); }); row('Jobs done', String(save.jobs), 'Best ' + money(max(save.best, save.cash)), null, true); }
}
function call(k) { if (me.in) { car = null; me.in = false; } var a = cam.yaw, q = { x: me.x + sin(a) * 3.8, z: me.z + cos(a) * 3.8 }; bump(q, 2.4, me.y); own = mkCar(k, q.x, q.z, a + PI / 2); own.sc = cheat.tiny ? .5 : 1; me.y = ground(me.x, me.z, me.y); mode(); toast(CARS[k].n + ' is here'); }
function code(c) {
	function flip(k, on, off) { cheat[k] = !cheat[k]; toast(cheat[k] ? on : off); }
	switch (c) {
		case '1': case '2': if (me.in) toast('Get out of the car to dance'); else { me.dance = +c; toast('Dance ' + c); } break;
		case '110': S.stars = 0; cops = []; toast('Police sent home'); break; case '120': cheat.nopolice = false; S.stars = 0; stars(5); toast('Five stars. Run!'); break;
		case '121': flip('jump', 'High jump on', 'High jump off'); break; case '130': flip('nopolice', 'No police', 'Police are back'); if (cheat.nopolice) { S.stars = 0; cops = []; } break;
		case '777777': save.all = 1; store(); toast('All cars unlocked', true); break; case '311': flip('fast', 'Super speed on', 'Super speed off'); break; case '31': flip('tiny', 'Tiny car', 'Normal car'); if (own) own.sc = cheat.tiny ? .5 : 1; break;
		case '87245': flip('trail', 'Money trail on', 'Money trail off'); break; case '782883': flip('gold', 'Golden Sheru', 'Back to white'); break;
		default: toast('Nothing happens with ' + (c || 'no number')); return false;
	} beep(700, 1200, .2); return true;
}

/* ---------- loop, controls, start ---------- */
var last = 0, slow = 0, frames = 0, auto = true;
function loop(t) {
	if (!running) return; requestAnimationFrame(loop); var dt = min(.05, (t - last) / 1000 || .016), raw = t - last; last = t; if (document.hidden) return; if (!paused) { update(dt / 2); update(dt / 2); } draw();
	/* step quality down on slow phones */
	if (auto && raw < 400 && ++frames > 40) { slow = slow * .96 + raw * .04; if (slow > 30 && frames > 120) { if (scale > .75) scale -= .2; else if (!low) low = true; else auto = false; frames = 0; slow = 16; } }
}
function hold(b, k) { function d(e) { e.preventDefault(); e.stopPropagation(); touch[k] = 1; b.classList.add('on'); try { b.setPointerCapture(e.pointerId); } catch (x) {} } function u() { touch[k] = 0; b.classList.remove('on'); } b.addEventListener('pointerdown', d); ['pointerup', 'pointercancel', 'lostpointercapture'].forEach(function (n) { b.addEventListener(n, u); }); }
function build() {
	root = document.createElement('div'); root.className = 'cg'; root.tabIndex = -1; root.setAttribute('role', 'application'); root.setAttribute('aria-label', 'Sheru City Drive game');
	root.innerHTML = '<canvas></canvas><div class="cg-hud"><div class="cg-tl"><canvas class="cg-map" width="132" height="132"></canvas><b class="cg-cash"></b></div><div class="cg-job"><b></b><span></span></div><div class="cg-tr"><b class="cg-stars"></b><span class="cg-bust"><i></i></span><b class="cg-speed"></b><div class="cg-dash" hidden><b>1</b><span class="r"><i></i></span><span class="n"><i></i></span><small>Boost</small></div></div><div class="cg-drift"><b></b><span></span></div><div class="cg-toast" role="status"></div></div><div class="cg-joy"><i></i></div><div class="cg-steer"><button type="button" data-h="left" aria-label="Steer left">&#9664;</button><button type="button" data-h="right" aria-label="Steer right">&#9654;</button></div><div class="cg-act"><button type="button" data-h="run" class="foot">Run</button><button type="button" data-h="jump" class="foot">Jump</button><button type="button" data-h="boost" class="wheel">Boost</button><button type="button" data-h="hand" class="wheel dr">Drift</button><button type="button" data-h="rev" class="wheel">Brake</button><button type="button" data-h="gas" class="wheel gas">Gas</button></div><div class="cg-top"><button type="button" class="cg-enter">Drive</button><button type="button" class="cg-ph">Phone</button><button type="button" class="cg-x">Exit</button></div><p class="cg-help">Arrows or WASD to move. E: get in or out. Space: jump, or drift in a car. Shift: run, or boost. P: phone. Drag to look around.</p><div class="cg-phone" hidden><div class="cg-tabs"><button type="button" data-t="cars">Cars</button><button type="button" data-t="dial">Dial</button><button type="button" data-t="set">Settings</button><button type="button" class="cg-close">Close</button></div><div class="cg-pbody"></div></div>';
	document.body.appendChild(root); cv = root.firstChild; function q(s) { return root.querySelector(s); }
	ui = { hud: q('.cg-hud'), cash: q('.cg-cash'), stars: q('.cg-stars'), job: q('.cg-job b'), jobt: q('.cg-job span'), speed: q('.cg-speed'), dash: q('.cg-dash'), gear: q('.cg-dash b'), rpm: q('.cg-dash .r i'), nos: q('.cg-dash .n i'), drift: q('.cg-drift'), bust: q('.cg-bust i'), map: q('.cg-map'), toast: q('.cg-toast'), enter: q('.cg-enter'), phone: q('.cg-phone'), pbody: q('.cg-pbody'), tabs: [].slice.call(root.querySelectorAll('.cg-tabs [data-t]')) };
	root.querySelectorAll('[data-h]').forEach(function (b) { hold(b, b.dataset.h); }); ui.enter.onclick = enterExit; q('.cg-ph').onclick = function () { phone(ui.phone.hidden); }; q('.cg-close').onclick = function () { phone(false); }; q('.cg-x').onclick = stop; ui.tabs.forEach(function (b) { b.onclick = function () { tab(b.dataset.t); }; });
	/* look around */
	var drag = null; cv.addEventListener('pointerdown', function (e) { drag = { id: e.pointerId, x: e.clientX, y: e.clientY }; cv.setPointerCapture(e.pointerId); root.focus(); }); cv.addEventListener('pointermove', function (e) { if (!drag || drag.id !== e.pointerId) return; cam.yaw -= (e.clientX - drag.x) * .0055; cam.pitch = clamp(cam.pitch + (e.clientY - drag.y) * .004, -.25, 1.2); drag.x = e.clientX; drag.y = e.clientY; cam.free = 1.6; }); ['pointerup', 'pointercancel'].forEach(function (n) { cv.addEventListener(n, function () { drag = null; }); });
	var j = q('.cg-joy'), nub = j.firstChild, jid = null; function jm(e) { var r = j.getBoundingClientRect(), x = (e.clientX - r.left) / r.width * 2 - 1, y = (e.clientY - r.top) / r.height * 2 - 1, l = max(1, hyp(x, y)); x /= l; y /= l; joy.x = abs(x) < .12 ? 0 : x; joy.y = abs(y) < .12 ? 0 : -y; nub.style.transform = 'translate(' + x * 34 + 'px,' + y * 34 + 'px)'; } j.addEventListener('pointerdown', function (e) { e.preventDefault(); jid = e.pointerId; j.setPointerCapture(jid); jm(e); }); j.addEventListener('pointermove', function (e) { if (e.pointerId === jid) jm(e); }); ['pointerup', 'pointercancel'].forEach(function (n) { j.addEventListener(n, function () { jid = null; joy.x = joy.y = 0; nub.style.transform = ''; }); }); root.addEventListener('contextmenu', function (e) { e.preventDefault(); });
	setupGL(); fxInit(); unpack(); buildModels(); buildCity();
}
function kd(e) { if (!running) return; if (e.code === 'KeyP' && !e.repeat) { phone(ui.phone.hidden); return; } if (e.code === 'Escape') { if (!ui.phone.hidden) phone(false); return; } if (paused) return; if (e.code === 'KeyE' && !e.repeat) enterExit(); if (/^(Arrow|Space|Key[WASD]|Shift)/.test(e.code)) { keys[e.code] = 1; e.preventDefault(); } root.classList.add('kbd'); }
function ku(e) { keys[e.code] = 0; }
function stop() { running = false; store(); if (AC) AC.suspend(); root.hidden = true; document.documentElement.classList.remove('cg-open'); if (document.fullscreenElement) document.exitFullscreen(); if (back) back.focus(); }
var back;
window.sheruCity = function (btn) {
	back = btn; sound(); if (!root && R3 === null && !loadModels.d) { loadModels.d = 1; btn.textContent = 'Loading'; btn.disabled = true; loadModels().then(function () { btn.disabled = false; btn.textContent = 'Play now'; try { window.sheruCity(btn); } catch (e) { btn.textContent = 'This browser cannot run the game'; } }); return; } if (!root) { try { build(); } catch (e) { if (root) root.remove(); root = null; throw e; } window.addEventListener('keydown', kd); window.addEventListener('keyup', ku); window.addEventListener('blur', function () { keys = {}; }); start(); mode(); if (location.hash === '#cgtest') window.__cg = { get s() { return { me: me, own: own, S: S, job: job, save: save, cops: cops, traffic: traffic, low: low, scale: scale, r3: !!R3, parked: parked, fx: FX, slow: slow, cam: cam, cash: cash.length, cheat: cheat }; }, step: function (n, f) { for (var i = 0; i < n; i++) update(1 / 60); draw(); }, code: code, call: call, enter: enterExit, keys: function (k, v) { keys[k] = v; }, go: function (x, z, yaw) { me.x = x; me.z = z; me.y = 1; cam.yaw = yaw; if (car) { car.x = x; car.z = z; car.h = yaw; car.v = car.vx = car.vz = car.w = 0; } }, places: places }; }
	root.hidden = false; document.documentElement.classList.add('cg-open'); running = true; paused = false; ui.phone.hidden = true; last = performance.now(); sound(); root.focus(); if (root.requestFullscreen && matchMedia('(pointer: coarse)').matches) root.requestFullscreen().catch(function () {}); toast('Get in the gold car and follow the red dot', true); requestAnimationFrame(loop);
};
})();
