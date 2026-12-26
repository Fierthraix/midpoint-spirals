#set document(title:"Contact laws and sharp thresholds for sequential polygonal spirals",
  description:"Variable interior division, incidence geometry, an optimal delay for weakly convex data, and extremal diameter contraction")
#let ink=rgb("#142739")
#let dim=rgb("#415d72")
#let accent=rgb("#125395")
#let rust=rgb("#b23d1e")
#let faint=rgb("#c2d3df")
#let sans=("Avenir Next","Helvetica Neue","Libertinus Serif")
#let label(s)=text(font:sans, size:8.4pt, weight:"semibold",tracking:.9pt,fill:accent,upper(s))
#let rule()=line(length:100%,stroke:0.55pt+faint)
#set page(paper:"us-letter",margin:(left:71pt,right:71pt,top:66pt,bottom:57pt),
header: context {
  let pg=counter(page).get().first()
  label(if pg==1 {"Discrete geometry"} else {"Sequential polygonal spirals"})
  h(1fr)
  text(font:sans,fill:dim,size:9pt,if pg==1 {"Research preprint"} else {"Contact laws and sharp thresholds"})
  v(-5pt)
  rule()
},footer: context {
  rule()
  v(-4pt)
  text(font:sans,fill:dim,size:8.7pt)[Midpoint Spirals #h(3pt) / #h(3pt) Sequential geometry]
  h(1fr)
  text(font:sans,size:9pt,fill:dim,counter(page).display("1 / 1",both:true))
})
#set text(font:("Libertinus Serif","STIX Two Text"),fill:ink,lang:"en",size:12.6pt)
#set par(leading:6.35pt,spacing:11.5pt,justify:true)
#show math.equation: set text(font:"New Computer Modern Math",size:1em)
#show math.equation.where(block:true): set block(above:9.5pt,below:9.5pt)
#show raw: set text(font:("Menlo","DejaVu Sans Mono"),size:8.9pt,fill:accent)
#show link: set text(fill:accent)
#let sec(i,t)=block(above:0pt,below:15pt)[#text(size:23pt,weight:"medium")[#text(accent)[#i]#h(10pt)#t]]
#let sub(t)=block(above:14pt,below:8pt)[#text(size:14.4pt,weight:"semibold",fill:accent)[#t]]
#let thm(num,name,b)=block(above:10pt,below:10pt,inset:(x:11pt,y:9pt),width:100%,fill:rgb("#f0f5f9"),stroke:(left:1.6pt+accent))[
  #set par(leading:5.5pt)
  #text(weight:"semibold",fill:accent)[Theorem #num#h(5pt)·#h(5pt)#name.] #b]
#let fig(name,w:100%)=align(center,image("figures/"+name+".svg",width:w))
#let cap(num,b)=block(above:7pt,below:11pt)[#set par(justify:false,leading:3.6pt)
  #text(font:sans, size:9.25pt,fill:dim)[#text(accent,weight:"semibold")[Fig. #num]#h(6pt)#b]]
#let done=box(width:6pt,height:6pt,stroke:.7pt+accent)
#let proof=[#emph[Proof.]#h(3pt)]
#let url="https://github.com/Fierthraix/midpoint-spirals"
#let a(x) = text(x,fill:accent)
#let refmark(x) = text(size:10pt,fill:accent)[\[#x\]]
#let short(i)=text(fill:accent,weight:"semibold")[#i]
#set heading(numbering:none)
#show heading.where(level:1): it => block(above:0pt,below:15pt)[#text(size:23pt,weight:"semibold")[#it.body]]
#let headingpage(i,t)=heading(level:1,outlined:true,bookmarked:true)[#text(accent)[#i]#h(10pt)#t]

#block(above:0pt,below:12pt)[
  #set par(leading:3pt,justify:false)
  #text(size:30pt,weight:"medium",tracking:-.4pt)[Contact laws and sharp thresholds\ for sequential polygonal spirals]
]
#text(font:sans,size:10pt,fill:dim)[#link(url)[Fierthraix / midpoint-spirals] #h(5pt) · #h(5pt) With machine-checked proofs in Lean 4]
#v(7pt)
#rule()
#v(1pt)
#block(inset:(x:12pt))[
*Abstract.* Starting from $n$ ordered points, append one point at a time by the rule
$ p_(k+n) = (1-a_k)p_k + a_k p_(k+1), quad 0 < a_k < 1. $
We characterize when the line through a given edge meets later strokes only at the prescribed contacts. For a strictly convex seed in cyclic order, the only possible index gaps are $1,n-1,n$, for every sequence of interior ratios. For weakly convex seeds the two strokes at the scheduled return suffice to detect every failure on a nonzero edge. If these seeds are noncollinear and $n≥4$, the law holds from edge $(n-2)^2$ onwards. We characterize equality and prove that distinct starting vertices reduce the sharp threshold by one. We also obtain the best possible diameter contraction factor at the first uniform contraction time. Summable fractions give a different limit geometry. A strictly convex seed then approaches a nondegenerate polygon in cyclic order, with precisely the same contact pattern as a convergent midpoint walk.
]
#v(2pt)
#fig("contacts",w:96%)
#cap(1)[Two hexagons, 64 added strokes apiece. The left uses midpoints. The right repeats the ratios 0.32, 0.68, 0.52, 0.23, 0.70, 0.46, 0.59. The first added stroke is blue. Only the second (green), sixth and seventh (orange) strokes meet its line.]
#sub[From limits to intersections]
#text(size:11.3pt)[The square problem in #refmark(2) and #refmark(3) asks where the pen ends up. We ask which of its past strokes the pen can ever touch. Allowing a new fraction at each step separates these questions.]

#sub[Guide to the results]
#text(size:11.3pt)[Pages 3–6 give exact tests for a stroke. Pages 7–9 determine the last possible failure. Pages 10–13 explain when the pen converges to one point and when it keeps tracing a polygon. Proofs in Lean and historical sources are listed on pages 14–15.]
#v(1fr)
#text(size:10pt,fill:dim)[*Keywords* #h(6pt) Convex polygons, iterative geometry, variable averaging, scrambling index, formal proof.]

#pagebreak()
#headingpage("1","The ordered construction")

Let $n≥3$ and choose a list $p_0,…,p_(n-1)$ in the real plane. A *schedule* is any real sequence $(a_k)_(k≥0)$ with $0<a_k<1$. At step $k$, append the point
$ p_(k+n) = (1-a_k)p_k + a_k p_(k+1). quad quad (1) $
The indices on the right are smaller than $k+n$, giving existence and uniqueness by induction. The *window* $W_k$ is the ordered list $(p_k,…,p_(k+n-1))$. One step drops the first entry and appends the new point. The schedule may be chosen while drawing. No independence, periodicity or common lower bound is assumed.

#sub[What counts as a contact]
Write $e_i(s)=(1-s)p_i+s p_(i+1)$. We use the whole line $s∈RR$ for the earlier edge and the closed stroke $0≤t≤1$ for the later one. Say that the *contact law* holds at $i$ if, for every $j>i$, equality $e_i(s)=e_j(t)$ is equivalent to one of the following three rows.
#align(center)[
#table(columns:(1.25fr,1fr,1fr,2.2fr),align:(center,center,center,left),
inset:(x:7pt,y:5.5pt),stroke:(x:none,y:.45pt+faint),
[$j-i$],[$s$],[$t$],[Contact],
[$1$],[$1$],[$0$],[Shared endpoint],
[$n-1$],[$a_i$],[$1$],[Arrival at the division point],
[$n$],[$a_i$],[$0$],[Departure from the same point],
)]
This definition records the parameters. In particular it rules out a zero-length earlier edge, whose starting and ending parameters would represent the same point. Restricting $s$ to $[0,1]$ gives all ordinary segment contacts whenever the law holds.

#sub[How the numbering matches a drawing]
The first added stroke is $e_(n-1)$. The original closing side from $p_(n-1)$ back to $p_0$ is part of the frame only. With $n=4$ take
$ p_0=(-1,-1), quad p_1=(-1,1), quad p_2=(1,1), quad p_3=(1,-1). $
At the midpoint setting, the new points begin $(-1,0),(0,1),(1,0),(0,-1/2)$. Thus strokes 2, 4 and 5 meet the line of stroke 1. Theorem 1 excludes all other visits throughout the infinite walk.

#fig("square",w:98%)
#cap(2)[The original square, one stroke at a time. The green stroke shares the tip of the blue one. The fourth stroke reaches the blue midpoint. The fifth leaves it.]

#pagebreak()
#headingpage("2","A finite test for an infinite drawing")
Write $[A,B,C]=(B_y-A_y)(C_x-A_x)-(B_x-A_x)(C_y-A_y)$ for signed double area, positive on the right of the directed line $A B$. For a fixed edge $i$ put $H(X)=[p_i,p_(i+1),X]$ and $h_j=H(p_j)$. This affine functional obeys (1).

#thm(1,"Local characterization")[
The contact law holds at $i$ if and only if the $n-2$ numbers
$ h_(i+2), h_(i+3), …, h_(i+n-1) $
are either all strictly positive or all strictly negative. No assumption is needed on the rest of the drawing.
]

#fig("test",w:82%)
#cap(3)[The blue line is tested against three further vertices. Left, they are all below it. Right, the line is crossed twice before the scheduled return. The orange segment is the required arrival in both cases.]

#proof *Necessity.* The law forces $p_i≠p_(i+1)$. If they coincided, $e_i(0)=e_(i+1)(0)$ would be an extra contact. For a nonzero edge, $H(X)=0$ exactly when $X$ lies on its line, as follows by solving in a nonzero coordinate of its direction vector.

None of the tested vertices can lie there. At index $j$ in the test range, taking $t=0$ in the table would give an illegal equality. If two successive heights $x,y$ in the range had opposite signs, their connecting stroke would meet the line at the interior parameter $x/(x-y)$. Thus the heights have a common strict sign.

*Sufficiency.* Reflect the picture if necessary so that all tested heights are positive. The first two heights vanish. For every $k≥i$, (1) gives
$ h_(k+n)=(1-a_k)h_k+a_k h_(k+1). $
All subsequent heights are nonnegative. A new zero requires two consecutive zeros. The initial pair produces $h_(i+n)=0$, and that zero is isolated because $n≥3$. By induction the complete zero set for $j≥i$ is $\{i,i+1,i+n\}$.

Every later open stroke has positive height since its endpoints cannot both have zero height. Its only possible contacts are therefore its endpoints. The earlier edge has a unique parameter for each point on its line. Substitution in (1) gives exactly the three rows on page 2. #done


#pagebreak()
#headingpage("3","Separation and projection")

#sub[Why a convex seed works forever]
Call a window *strictly clockwise* if every triple in increasing index order has positive signed area. Call it *weakly clockwise* if every such area is nonnegative. For the weak case we will require separately that some triple has positive area. This allows both repeated vertices and straight portions. Reversing the sign convention gives the counterclockwise version by reflection.

For $b<i<j<b+n$, cyclic symmetry and affinity give
$ [p_i,p_j,p_(b+n)] = (1-a_b)[p_b,p_i,p_j]+a_b[p_(b+1),p_i,p_j]. quad (2) $
The last term vanishes if $i=b+1$. Otherwise its indices are increasing. The first triple always has increasing indices. Triples that do not involve the new point are unchanged. Consequently either kind of order is preserved by every step.

#thm(2,"Strict seeds and clearance")[
Every edge of a strictly clockwise walk obeys the contact law. Fix any edge $i$ satisfying the positive test of Theorem 1, and let
$ d_i=min_(i+n+1≤r≤i+2n) H(p_r). $
Then $d_i>0$ and every point of every closed stroke $e_j$ with $j≥i+n+1$ has height at least $d_i$. The minimum is attained. Every subsequential limit of points chosen on successively later strokes also has height at least $d_i$.
]

#proof Order preservation gives the hypothesis of Theorem 1 at every edge of a strict walk. For the local statement the only zero in the return phase is at $i+n$. All $n$ tested heights are therefore positive. Every later height is a convex combination of two already bounded heights. The same holds along each closed stroke. The minimizing vertex belongs to the tail, and continuity carries the bound to any limit. #done

Dividing $d_i$ by $norm(p_(i+1)-p_i)$ puts the separation in distance units. This is a finite computation for one fixed line. There is no assertion of a common positive separation for all the lines.

#sub[Higher dimensions]
Let the walk take values in a real vector space $V$ admitting an affine map $F:V→RR^2$ under which the initial list is strictly clockwise. Then the contact table holds in $V$. Indeed, $F$ commutes with (1) and with both parameterizations, so any equality upstairs gives the same parameters in the plane. Conversely each row is an identity already in $V$. For one edge, strict support in its projected window suffices. The map may have a kernel, and the argument requires no metric on $V$.

#pagebreak()
#headingpage("4","Which edges can fail?")

When flat triples are present, a single straight run can cause unplanned contacts. Yet the decision about an edge can be made from just two signs. Continue to write $h_j=[p_i,p_(i+1),p_j]$.

#thm(3,"Two tests and schedule independence")[
For a weakly clockwise seed, edge $i$ obeys the contact law exactly when
$ h_(i+2)>0 quad "and" quad h_(i+n-1)>0. $
If two weakly clockwise initial lists have exactly the same zero triples, the set of indices obeying the contact law is identical for both walks, under any two interior schedules.
]

#proof By (2) every window is weakly clockwise. Necessity follows from Theorem 1. For sufficiency put $A=p_i,B=p_(i+1),D=p_(i+2),F=p_(i+n-1)$. Write $H(X)=[A,B,X]$. If $C$ occurs strictly between $D$ and $F$, expansion of the two-dimensional determinants gives
$ H(C)([A,D,F]+H(D)) = [A,D,C] H(F) + [B,C,F] H(D) + H(D) H(F). $
The last summand is strictly positive and the other two are nonnegative. Hence $H(C)≠0$, forcing $H(C)>0$. All interior tests now hold. When there is no intermediate $C$, this step is unnecessary.

For the second assertion record a bit for every ordered triple of positions in the window, one for positive area and zero for zero area. Equation (2) updates each new bit by the logical OR of two older bits, with a repeated index counted as zero. Both coefficients in (2) are positive, so their sizes never enter this computation. Induction gives identical patterns in all later windows. The two signs deciding the law are among these bits. #done

#sub[What the two tests measure]
For $i≥1$, (2) with $b=i-1$ gives
$ h_(i+n-1) = (1-a_(i-1))[p_(i-1),p_i,p_(i+1)]. $
Thus the two tests are precisely the strict turns at the two ends of the edge. This is the link between ordinary local geometry and every future meeting of a segment with a fixed infinite line.

#sub[What can change with the schedule?]
The contact locations change with the fractions. Even the lengths of the strokes and the number of limiting vertices can change. A list of zero triples suffices to determine every index at which the contact table holds. The next result shows how to detect a failure directly on the drawing.



#pagebreak()
#headingpage("5","Two strokes decide every later contact")

It might seem that testing the entire supporting line is much stricter than testing only the drawn edge. Under weak convexity there is no difference. In fact, only two later strokes need to be inspected.

#thm(4,"The return test")[
For any weakly clockwise seed and any edge $e_i$, the following are equivalent.

#enum(spacing:4pt,
[The contact law holds on the whole earlier line.],
[The same table holds when both parameters are restricted to $[0,1]$.],
[The edge is nonzero, and neither $e_(i+n-1)$ nor $e_(i+n)$ meets it with both parameters strictly between zero and one.])

If the edge is nonzero and the law fails, one of these two strokes lies on the open earlier segment for an entire interval of parameters next to the division point.
]

#fig("return",w:95%)
#cap(4)[Two four-point starts with a flat side. The first edge is blue. The two orange strokes arrive at its midpoint and leave it. On the left, the arriving stroke retraces part of the edge. On the right, the departing stroke does.]

#proof The first condition implies the second by restriction. The second rules out a zero edge by the extra equality at $s=t=0$ with the next stroke. It also precludes either interior meeting.

Suppose the first condition fails and the edge is nonzero. By Theorem 3 at least one of the two tested heights vanishes. If $h_(i+n-1)=0$, the arriving stroke lies on the line. If $h_(i+2)=0$, equation (1) gives $h_(i+n+1)=0$ as well, so the departing stroke lies on the line.

In either case measure $t$ from the division point, reversing the arriving stroke if needed. The earlier line parameter is
$ s(t)=(1-t)a_i+t v, $
where $v$ is the parameter of the other endpoint. Since $0<a_i<1$, continuity gives $0<s(t)<1$ for all sufficiently small $t>0$. This contradicts the third condition and proves the interval assertion. #done

The parameter convention matters for repeated vertices. If the offending later stroke has length zero, the interval can describe a single point. Every sharp threshold below applies to the actual segments as well as to the earlier lines.


#pagebreak()
#headingpage("6","The sharp delay")

Assume $n≥4$. In this section the seed is weakly clockwise and contains a strictly positive triple. Call such a triple a *witness*. Let
$ T=(n-2)^2, quad K=T-1=3+(n-4)n. $

#thm(5,"Uniform threshold")[
For every fixed interior schedule, all edges $e_i$ with $i≥T$ obey the contact law, for every such seed. No smaller universal threshold works. The law fails at $T-1$ exactly when $p_2=p_3=…=p_(n-1)$. For pairwise distinct entries the optimal threshold is $T-1$.
]

#sub[Transporting a witness]
A block means consecutive entries of the walk. Suppose a block of length $w+1≤n$, with $w≥3$, contains a witness. The $w$ internal division points of its adjacent pairs, taken in order, also contain a witness.

#fig("transport",w:81%)
#cap(5)[Five entries shrink to four and then to three. The highlighted paths preserve a witness in increasing order. Each row starts exactly $n$ indices after the previous one.]

To prove this, number the old positions from 0 to $w$. If the witness occupies $u<v<z$, select the new positions
$ x=min(u,w-3), quad y=min(v,w-2), quad r=min(z,w-1). $
Then $x<y<r$. Each old position belongs to the pair defining its selected point. Apply (2) three times. First transfer $u$ to the end of the triple using pair $x$, then $v$ using pair $y$, then $z$ using pair $r$. At each transfer the other two entries come strictly after the pair's first position and before the new index. The strict summand therefore survives. This proves the claim.

#sub[Getting a shorter block early]
Every full window contains a witness. If a witness uses the dropped vertex, (2) transfers that vertex to the end while keeping the other two. Otherwise it stays in the window. We next show that for every $b≥0$ the shorter block
$ p_(b+3),p_(b+4),…,p_(b+n+1) $
already contains a witness. This three-position offset determines the exact threshold.

#pagebreak()
#headingpage("7","The upper bound and its equality case")

Choose a witness in $W_b$ whose last index is at least $b+3$. Such a choice is possible. If the first three entries $A,B,C$ form the only candidate, take $D=p_(b+3)$ and use
$ [A,B,C]=[A,B,D]+[B,C,D]-[A,C,D]. $
The subtracted area is nonnegative, so at least one of the first two terms is positive.

Of the chosen entries, at most two lie in the first three positions. With none, keep the witness. With one, transfer it via a pair starting at $b$ or $b+1$. With two, the earlier belongs to the pair at $b$ and the later to the pair at $b+1$. Applying (2) in that order gives a witness ending in the two new entries. This proves the shorter-block claim.

#sub[From turns to lines]
Starting from that block of length $n-1$, apply the transport argument $n-4$ times. Three entries remain, so their area is positive. Their first index is
$ b+3+(n-4)n=b+K. $
Thus every consecutive triple starting at index $K$ or later is strict. At $i≥K+1$, both turns required by Theorem 3 are strict. This proves the upper bound $T$ for lines. Theorem 4 transfers it to segments.

#sub[What happens one step earlier?]
Suppose there is a distinct adjacent pair $p_r,p_(r+1)$ in $p_2,…,p_(n-1)$. The block $p_2,…,p_n$ must then contain a witness. Otherwise all entries in this block are on the line through that pair. The heights of $p_0$ and $p_1$ relative to the pair are nonnegative by cyclic symmetry. Their strict mixture $p_n$ has height zero, so both heights vanish. This contradicts the existence of an initial witness.

Transport from this block instead, starting one position earlier. The extra positive triple starts at $K-1$. Together with the positive turn at $K$, it gives the law at $K$.

Conversely, suppose $p_2=…=p_(n-1)=C$. Each sweep of adjacent divisions shortens this constant run by just one position. After $n-4$ sweeps we have $p_(K-1)=p_K=C$. Thus $p_(K+n-1)=C$ as well. Edge $e_(K+n-2)$ arrives at the *start* of $e_K$, an extra contact even for the finite segment. The seed $0, "i",1,…,1$ in complex coordinates realizes this case for every schedule. #done

#pagebreak()
#headingpage("8","Distinct entries and stroke numbers")

If all entries are distinct, the equality case on page 8 is excluded. To show that this saves exactly one position, start with
$ p_0=(0,-1), quad p_j=(j,0) quad (1≤j<n). $
The seed is weakly clockwise. A triple with first index 0 and subsequent indices $j<k$ has area $k-j$ in our doubled convention. All other triples are flat.

The run on the horizontal axis has $n-1$ entries. As in the preceding proof, $n-4$ sweeps leave three axial entries starting at $1+(n-4)n=T-3$. For $i=T-2$, both endpoints of $e_i$ are axial and $p_(i+n-1)$ lies on that axis too, being a division point of $p_(i-1),p_i$. The second test of Theorem 3 fails. This completes the distinct case of Theorem 5. #done

#sub[When to start counting]
Edge indices start at zero and include the first $n-1$ sides. To count only added strokes, number the first stroke 1. Stroke $t$ is edge $n-2+t$. Thus the guaranteed first stroke in the weak class is $(n-2)(n-3)$. Distinct entries save one stroke. With a strictly convex seed the law holds immediately.

#align(center)[#table(columns:(.65fr,1.25fr,1.4fr,1.6fr),align:center,stroke:(x:none,y:.5pt+faint),inset:(y:6pt,x:4pt),
[$n$],[First safe edge $T$],[First safe stroke],[With distinct entries],
..(4,5,6,7,8,10,12).map(n=>{
  let t=(n - 2)*(n - 3)
  (str(n), str((n - 2)*(n - 2)), str(t), str(t - 1))
}).flatten())]
#block(inset:(x:4pt))[
#text(size:10.3pt,fill:dim)[*Table 1.* Worst-case guarantees for noncollinear weakly clockwise lists. Each entry is the beginning of an uninterrupted tail of edges satisfying the law. An individual walk can satisfy it earlier.]
]

For $n=3$ a noncollinear weakly clockwise triple is already strict. The first added stroke is safe, as is the whole initial indexed chain. The requirement of some positive area in Theorem 5 is essential. A constant seed, for example, gives a constant walk and never satisfies the parameter law.


#pagebreak()
#headingpage("9","The first guaranteed contraction")

The contact table needs no restriction on the ratios beyond strict interiority. To study size, first assume the stronger condition $δ≤a_k≤1-δ$ for every $k$, where $0<δ≤1/2$. Let $D_k$ be the diameter of $W_k$, the largest distance between its entries. This part works in every real normed space with $n≥2$ and arbitrary initial data. Define
$ m=floor(n/2), quad B=floor((n-1)^2/2)+1, quad ρ=1-δ^m. $

#thm(6,"Optimal contraction")[
For every $k$, we have $D_(k+B)≤ρ D_k$. No smaller lag guarantees a strict decrease for all nonconstant seeds. At lag $B$, the factor $ρ$ cannot be reduced. Both sharpness examples already occur on the real line.
]

#sub[Proof of the bound]
All later entries lie in the convex hull of $W_k$. Its diameter is $D_k$ by the triangle inequality applied to convex combinations, so $D_k$ is nonincreasing. We find one point contributing to both entries of each pair in $W_(k+B)$.

For any $r≥k+1$, the entry $p_r$ contributes to $p_(r+n-1)$ and $p_(r+n)$ with coefficients at least $δ$. Consequently for every integer $d≥0$, each position from
$ r+d(n-1) quad "through" quad r+d n $
has a representation with coefficient at least $δ^d$ on $p_r$ and the rest a nonnegative combination of tail points. Indeed, each of the $d$ steps may independently add $n-1$ or $n$. Expand along the chosen path, leaving all other parents unexpanded.

Take indices $x=k+B+i$ and $y=x+g$ in this window with $0≤i≤i+g<n$. Put $h=floor((n-1)/2)$. Directly from the formula, $B>h(n-1)$ and $B>(m-1)n$.

*Short gap.* If $g≤h$, take $r=x-h(n-1)$. Both indices belong to the interval at depth $h$.

*Long gap.* If $g>h$, take $r=x-(m-1)n$. Then $x$ is the right endpoint at depth $m-1$ and $y$ belongs to the interval at depth $m$, since $n-m≤g≤n-1$.

Either choice gives $r≥k+1$. Retain exactly $δ^m$ of the common point in each expansion. The remaining normalized combinations are at most $D_k$ apart. Subtraction gives the claimed factor. #done

#pagebreak()
#headingpage("10","Why neither bound can improve")

Write $c=n-m=ceil(n/2)$. For any start $s$, a constant run of length $l$ leaves one copy of its value at index $s+(l-1)n$ after $l-1$ sweeps. Consider the two runs of lengths $c,m$ beginning at $s$ and $s+c$. The two resulting positions are
$ {s+(c-1)n, s+c+(m-1)n}={s+B-1, s+B-1+m}. $
Here the braces indicate an unordered pair. For $n=2m$ we have $B-1=(m-1)n$. For $n=2m+1$ we have $B-1=c+(m-1)n$ and the order reverses.

*Time.* Use $s=0$, with $c$ zeros followed by $m$ ones. The two positions still have distance one in $W_(B-1)$, regardless of the fractions. By monotonicity the diameter has never dropped.

*Factor.* Use constant fractions $a_k=δ$ and start with a single one, then $c$ zeros, then $m-1$ ones. The new entry $p_n$ is $1-δ$. Now take $s=1$. The first run still gives zero. In the second run of length $m$ the last entry has a deficit $δ$ from one, and the others have none. Each sweep multiplies the sole deficit by $δ$. The surviving value is $1-δ^m$, so $W_B$ attains the bound. This proves Theorem 6. #done

#fig("overlap",w:89%)
#cap(6)[The six-point midpoint rule at times 12 and 13. Each row represents a current vertex and each column a seed. A colored square indicates a positive coefficient. The marked rows have disjoint supports on the left. On the right one column is shared (orange), with smaller coefficient $1/8$.]

#sub[The connection to stochastic matrices]
One update shifts rows and appends a mixture of the first two. Its support is a directed cycle with a single shortcut, up to relabeling. The first time every pair of rows shares a column is the scrambling index. The value $B$ for this graph is known #refmark(5). The proof above gives a quantitative bound on the common contribution for independently varying ratios and exhibits equality at that time.


#pagebreak()
#headingpage("11","Length and convergence")

The diameter estimate gives a stopping rule for drawings. For every integer $r≥0$ the entire tail starting at $k+r B$ has diameter at most $ρ^r D_k$. This follows by iteration and convexity. In a complete space the vertices therefore converge to a point $L$, and
$ norm(p_j-L)≤ρ^r D_k quad (j≥k+r B). $
Each block of $B$ consecutive edges starting there has length at most $B ρ^r D_k$. Summing the successive geometric bounds gives
$ sum_(j=k+r B)^infinity norm(p_(j+1)-p_j) ≤ (B ρ^r D_k)/(δ^m). $
In particular the length is finite even without completeness. We make no optimality claim for this length estimate.

#sub[When the fractions have finite sum]
Now drop the uniform bound and suppose only that the schedule is interior and $sum_(k≥0) a_k < infinity$. The motion of one entry during its replacement can be very small. The distance the pen travels to reach that entry can still be large.

#thm(7,"Obstruction to convergence")[
In a real normed space with $n≥2$, the walk converges to $z$ if and only if every initial entry is $z$. In a complete space any nonconstant seed gives an infinite total length, yet each subsequence $(p_(i+r n))_(r≥0)$ has finite total length and converges.
]

#proof For a proposed limit $z$, put $S_k=sum_(j=0)^(n-1) norm(p_(k+j)-z)$. A step replaces just one term. Its decrease is at most $norm(p_(k+n)-p_k) = a_k norm(p_(k+1)-p_k)≤a_k S_k$, so
$ S_(k+1)≥(1-a_k)S_k. $
If $S_0>0$ every $S_k$ is positive. Choose $b$ so that $sum_(k≥b) a_k<1/2$. Induction gives $S_j≥(1-sum_(k=b)^(j-1) a_k) S_b≥S_b/2$ for all $j≥b$. This contradicts convergence to $z$. Conversely a constant seed stays constant.

A finite total length would force the full walk to be Cauchy, hence convergent in a complete space. On each residue class the distance to the next entry is at most $a_(i+r n) D_0$. These bounds have finite sum, so each such sequence converges there. #done

#pagebreak()
#headingpage("12","A polygon at the end of the walk")

#thm(8,"Persistence of a strict polygon")[
Suppose $n≥3$, the seed is strictly clockwise and the interior fractions have finite sum. Then the limits $q_i=lim_(r→infinity) p_(i+r n)$ satisfy $q_(i+n)=q_i$, and $q_0,…,q_(n-1)$ form a strictly clockwise polygon. No two of these $n$ limits coincide.
]

#proof Theorem 7 supplies the limits. Removing one initial term of a subsequence proves periodicity. Let $f_k$ be the smallest signed double area of an increasing triple in $W_k$. The first summand in (2) is at least $(1-a_k)f_k$, and the other is nonnegative. Unchanged triples still have area at least $f_k$. Thus
$ f_(k+1)≥(1-a_k) f_k. $
Since $f_0>0$, the same tail argument as on page 12 gives a fixed positive lower bound for all sufficiently late windows. Apply this bound at indices $r n$ and pass to the limit in each determinant. The limit triples are all positive, as required. #done

#fig("limits",w:90%)
#cap(7)[The same square after 48 added strokes. Left, the marked point is the exact midpoint limit. Right, the marks are the last four computed vertices, approximating four distinct limits. Late strokes nearly coincide at this scale.]

#sub[Two walks with exactly the same incidence pattern]
Take the square on page 2. With $a_k=1/2$, its weighted average $(p_0+2p_1+2p_2+2p_3)/7=(1/7,1/7)$ is invariant under shifting the window by one. Convergence forces this to be the limit. With $a_k=2^(-k-4)$ the fractions total $1/8$, so the walk instead approaches a strict quadrilateral and has infinite length. In both drawings the line through *any* stroke meets precisely the three later strokes specified on page 2. The list of meeting indices alone cannot tell the two behaviors apart.


#pagebreak()
#headingpage("13","Formal verification")

The proof development is distributed with this paper. The formal statements quantify over exact real division ratios. Each numbered row links to its proof in the repository. The plane is represented by the complex numbers with real scalar multiplication. The higher-dimensional results quantify over real vector spaces, adding a norm or completeness only where required.

#sub[How to read the formal statements]
`Rule` specifies (1). The definition `walk` constructs the sequence, and `exists_unique` proves uniqueness. `Law` is the three-row equivalence on page 2. In `Weak` every increasing triple has nonnegative area. `Rich` requires a positive triple in a specified block, and `Different` means the initial entries are pairwise distinct.

#block[
#set par(justify:false,leading:4pt)
#set text(size:11.1pt)
#table(columns:(.88fr,3.12fr),inset:(x:5pt,y:8.2pt),stroke:(x:none,y:.45pt+faint),
[*Result*],[*Principal declarations in* `Spiral.lean`],
[#link(url+"/blob/main/Spiral.lean#L1206")[1 · Local test]],[`local_iff`, `front_contact_iff`, `law_side`],
[#link(url+"/blob/main/Spiral.lean#L1534")[2 · Separation]],[`contact_iff`, `attained_clearance`, `tail_signed_distance`, `affine_front_contact_iff`, `affine_contact_iff`],
[#link(url+"/blob/main/Spiral.lean#L1224")[3 · Patterns]],[`two_checks`, `split_positive_iff`, `pattern_law`],
[#link(url+"/blob/main/Spiral.lean#L1618")[4 · Return]],[`return_interval`, `clean_iff_law`, `segment_iff_law`],
[#link(url+"/blob/main/Spiral.lean#L1258")[5 · Delay]],[`rich_first`, `rich_shorter`, `late_turn`, `sharp_threshold`, `last_iff`, `distinct_threshold`, `pen_threshold`, `triangle_law`],
[#link(url+"/blob/main/Spiral.lean#L1901")[6 · Diameter]],[`window_contraction`, `mixing_span_optimal`, `mixing_factor_optimal`, `uniform_error`, `uniform_length_decay`],
[#link(url+"/blob/main/Spiral.lean#L927")[7 · Length]],[`summable_limit_iff`, `infinite_length`, `residue_limit`],
[#link(url+"/blob/main/Spiral.lean#L1109")[8 · Polygon]],[`persistent_areas`, `limiting_polygon`, `counter_polygon`, `counter_contact`, `Midpoint.square_limit` in `Midpoint.lean`],
)
]

#sub[Reproduction]
The #link(url)[companion repository] pins Lean 4.24.0 and Mathlib. Run `lake build`, then `lake env lean Audit.lean` and `lake env lean SpiralAudit.lean`. The audits report dependencies for every public theorem in the two files. The 114 public theorems in `Spiral.lean` and 89 in `Midpoint.lean` use only standard Lean axioms. The drawings illustrate the statements and are separate from the proofs.


#pagebreak()
#headingpage("14","Prior work and scope")

The equilateral triangle construction appeared in a 1978 contest problem #refmark(1). Bos and Sands posed the square limit problem in 1991 #refmark(2). Its solution and editorial discussion cover a weighted invariant, constant interior divisions for the square and a regular polygon version #refmark(3). The editor also pointed to work by Janous #refmark(4). The bibliographic entry and abstract were available for this study, so the extent of any overlap with that article remains uncertain.

The sign update in (2) belongs to a broader tradition of studying polygon order by signs of minors and cyclic variation #refmark(6). On the metric side, the number $B$ in Theorem 6 agrees with the scrambling index of the Wielandt digraph #refmark(5). The support calculation alone does not specify how much weight two rows share.

#sub[What the present results add]
The sources examined did not supply the two-stroke equivalence, the optimal delay with its equality case, or the exact worst-case contraction factor at the first mixing time for arbitrary schedules with a fixed lower bound on both weights. These are candidate contributions. No claim of publication priority is made.

In particular, Theorems 6–8 leave a question about the intermediate regime. Which schedules with divergent $sum a_k$, but without a uniform bound away from both endpoints, force every seed to converge to one point?

#sub[References]
#block[
#set text(size:11.3pt)
#set par(justify:false,spacing:9pt,leading:5pt)
#refmark(1) R. A. Artino, A. M. Gaglione and N. Shell, _The Contest Problem Book IV_, MAA, 1982. 1978 AHSME, #link("https://files.eric.ed.gov/fulltext/ED239856.pdf#page=55")[problem 28, p. 39] and #link("https://files.eric.ed.gov/fulltext/ED239856.pdf#page=139")[solution, p. 123].

#refmark(2) L. Bos and B. Sands, #link("https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v17n08_Oct.pdf#page=17")[Problem 1679], _Crux Mathematicorum_ *17* (1991), 238.

#refmark(3) Con Amore Problem Group, #link("https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v18n08_Oct.pdf#page=27")[Solution to Problem 1679] and #link("https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v18n08_Oct.pdf#page=29")[editorial discussion], _Crux Mathematicorum_ *18* (1992), 248–250.

#refmark(4) W. Janous, #link("https://www.fachportal-paedagogik.de/literatur/vollanzeige.html?FId=2313394")[Punktiterationen auf Quadraten], _Wissenschaftliche Nachrichten_ *94* (1994), 29–32. Bibliographic record and abstract.

#refmark(5) M. Akelbek and S. Kirkland, #link("https://mural.maynoothuniversity.ie/id/eprint/2060/1/SK_coefficients.pdf#page=20")[Coefficients of ergodicity and the scrambling index], _Linear Algebra and its Applications_ *430* (2009), 1111–1130, Theorem 3.18.

#refmark(6) I. J. Schoenberg and A. Whitney, #link("https://numdam.org/item/CM_1951__9__141_0.pdf")[A theorem on polygons in $n$ dimensions with applications to variation-diminishing and cyclic variation-diminishing linear transformations], _Compositio Mathematica_ *9* (1951), 141–160.
]
