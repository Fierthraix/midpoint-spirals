#set document(title:"Midpoint spirals", description:"Convergence, exact geometry and length for an ordered midpoint construction")
#let ink = rgb("#172439")
#let blue = rgb("#1e49bc")
#let dim = rgb("#465976")
#let light = rgb("#d6e0ef")
#let coral = rgb("#ca431c")
#let sans = ("Helvetica Neue", "Arial", "Libertinus Serif")
#let small(body) = text(font:sans, size:9.4pt,fill:dim,body)
#let label(body) = text(font:sans, weight:"medium", size:9.1pt, tracking:1.05pt, fill:blue,upper(body))
#let cap(body) = block(above:10pt,below:10pt)[#set par(leading:4pt); #small(body)]
#let pic(name, w:100%) = image("figures/"+name+".svg",width:w)
#let title(body) = block(above:0pt,below:13pt)[#text(29pt,tracking:-.5pt,body)]
#let sub(body) = block(above:16pt,below:9pt)[#text(15.5pt,weight:"semibold",fill:blue,body)]
#let emphbox(body) = block(width:100%,fill:rgb("#eff4ff"), inset:(x:14pt,y:11pt),above:11pt,below:11pt)[#set text(fill:blue);#body]
#let divider() = line(length:100%,stroke:.6pt+light)
#set page(paper:"us-letter",margin:(x:56pt,top:63pt,bottom:58pt),header:context {
  let pg = counter(page).get().first()
  let labels=("The square","Convergence","Regular polygons","Geometry","Length","Error bounds","Contact and area","Backward iteration","Proof guide")
  if pg<=labels.len() {
    label(labels.at(pg - 1))
    h(1fr)
    small[Midpoint spirals]
    v(-4pt)
    divider()
  }
},footer:context {
  divider()
  v(-4pt)
  small[Geometry #h(5pt) / #h(5pt) Lean 4]
  h(1fr)
  small[#counter(page).display("1 / 1",both:true)]
})
#set text(font:"Libertinus Serif",size:12.3pt,fill:ink,lang:"en")
#set par(justify:false,leading:6.2pt,spacing:11pt)
#show math.equation.where(block:true): set block(above:11pt, below:11pt)
#show math.equation: set text(font:"New Computer Modern Math",size:1em)
#show link: set text(fill:blue)
#show raw: set text(font:("Menlo","DejaVu Sans Mono"),size:9.2pt)
#text(42pt,tracking:-.85pt)[Midpoint spirals]
#v(1pt)
#text(17pt,fill:dim)[Why the square misses its center]
#v(10pt)
#grid(columns:(1.24fr,1fr),gutter:20pt,align:horizon,
  pic("square"),
  [
    #text(14pt)[Start at the bottom right. Draw to the midpoint of the left edge, then to the midpoint of the top, then to the midpoint of the right.]

    The next target is the midpoint of the *first line you drew*. Keep going, one segment at a time.

    The cross marks the origin. The orange dot marks the exact limit
    #text(18pt,fill:blue)[$ L = (1/7, 1/7). $]
  ])
#v(7pt)
#divider()
#sub[The first four moves]
#grid(columns:(1fr,1fr,1fr,1fr),gutter:15pt,
  ..((1,[$(-1,0)$]),(2,[$(0,1)$]),(3,[$(1,0)$]),(4,[$(0,-1/2)$])).map(t=>align(center)[
    #pic("step"+str(t.at(0)))
    #v(4pt)
    #small[Step #t.at(0) #h(3pt) #t.at(1)]
  ]))
#cap[The new blue segment ends halfway along the orange one. In step 4 the orange segment runs from $(1,-1)$ to $(-1,0)$. The bottom edge stays in the drawing as a frame.]
#v(4pt)
*Why does this happen?* The order of the strokes breaks the symmetry. The lower-left corner gets just one vote in the final average. Each other corner gets two. This observation works for every regular polygon and, with the same weights, for any ordered list of initial points.

#pagebreak()
#title[An average that never moves]
Choose $n ≥ 3$ initial points $p_0, …, p_(n-1)$ in a real inner product space. For the square, order the vertices clockwise from the lower left. The pen starts at $p_(n-1)$. At step $k+1$, draw from $p_(k+n-1)$ to
$ p_(k+n) = (p_k+p_(k+1))/2, quad k = 0,1,2,… . $
Both indices on the right precede the new index. This determines a unique walk. The $n$ points $p_k, …, p_(k+n-1)$ form the current *window*.

#emphbox[*Theorem 1.* Put $W = 2n-1$. The points, and the entire segments joining consecutive points, converge to
$ L = (p_0+2p_1+…+2p_(n-1))/W = (2 sum_(j=0)^(n-1) p_j - p_0)/W. $]

#sub[Why these weights?]
Give the oldest point weight one and every other point weight two. Write the weighted sum as $S_k = 2 sum_(j=0)^(n-1) p_(k+j) - p_k$. In advancing the window, the first point disappears and the second loses half its weight. The new endpoint contributes exactly what they lost.
$ S_(k+1) - S_k = 2p_(k+n)-p_k-p_(k+1) = 0. $
So $S_k = W L$ for all $k$. It remains to show that the points actually come together.

#sub[Why the points converge]
Replace each point in the weighted sum by its squared norm to form
$ E_k = 2 sum_(j=0)^(n-1) norm(p_(k+j))^2 - norm(p_k)^2. $
Only three contributions change. By the parallelogram identity,
$ E_k - E_(k+1) = norm(p_k)^2 + norm(p_(k+1))^2 - 2 norm((p_k+p_(k+1))/2)^2
  = 1/2 norm(p_k-p_(k+1))^2. $
The nonnegative sequence $E_k$ decreases to a limit. Its successive drops tend to zero, so the edge lengths tend to zero. Each fixed gap $p_k-p_(k+j)$ is a sum of $j$ such differences and therefore tends to zero too. The invariant now gives
$ p_k - L = 2/W sum_(j=0)^(n-1) (p_k - p_(k+j)) ⟶ 0. $
Once both endpoints lie in a given open ball about $L$, the whole segment lies there by convexity. This proves the assertion for strokes as well as endpoints. #h(1fr) $square.stroked$

#pagebreak()
#title[One vertex sets the direction]
In the complex plane let $b$ be the center and $a ≠ 0$ the vector from $b$ to the first vertex. Take $q = exp(±frac(2 pi "i",n))$, with a minus sign for clockwise order. Then
$ p_j = b + a q^j quad (0 ≤ j < n). $
These vertices are distinct and all lie at distance $R = abs(a)$ from $b$. Since $q^n=1$ and $q≠1$, the geometric sum $1+q+…+q^(n-1)$ vanishes. The initial sum is $n b$. Inserting this and $p_0=b+a$ into Theorem 1 gives the following result.

#emphbox[*Theorem 2.* The limit lies on the ray from the center opposite the first vertex.
$ L = b - (p_0-b)/(2n-1), quad norm(L-b) = R/(2n-1). $
The displacement is nonzero. Reversing the traversal while keeping $p_0$ fixed gives the same limit.]

#grid(columns:(1fr,1fr,1fr,1fr),gutter:16pt,..(3,4,5,6).map(n=>align(center)[
  #pic("ray"+str(n))
  #v(2pt)
  $n = #n quad R / #str(2*n - 1)$
]))
#v(6pt)
#cap[The dark point is the first vertex, the hollow circle the center and the orange point the limit. Read the diagrams along the dashed diameter from the dark point toward the opposite side.]

#sub[Two useful coordinate systems]
*On the unit circle*, start at $p_0=1$ and proceed counterclockwise. The limit is $(-1/(2n-1),0)$. The 1992 account cited on page 9 uses this convention.

*In the viewer*, the center is the origin and the bottom edge lies on $y=-1$. Put $α=π/n$. The coordinates of vertex $j$ in clockwise order are
$ p_j = frac(1,cos(α)) (-sin((2j+1)α), -cos((2j+1)α)). $
The first vertex is $(-tan α,-1)$, and the pen starts at $(tan α,-1)$. Thus $L=frac(1,2n-1)(tan α, 1)$. In particular the four corners of the original square sum to zero. Its first corner is $(-1,-1)$, so its limit is $-(1/7)(-1,-1)=(1/7,1/7)$.

#pagebreak()
#title[Can a stroke ever hit the limit?]
No. For the regular polygons in the viewer, even extending each stroke in both directions would miss the limit.

For points $A,B,C$, write $[A,B,C]$ for the signed double area
$ (B_y-A_y)(C_x-A_x) - (B_x-A_x)(C_y-A_y). $
Positive means that $C$ is strictly to the right of the line directed from $A$ to $B$. Call a window *strictly clockwise* if the signed area is positive for every triple of its points taken in increasing index order.

*Theorem 3.* If the initial window is strictly clockwise, so is every later window. Moreover $[p_k,p_(k+1),L]>0$ at every step. Even the full line through any stroke misses $L$.

*Proof.* When the window advances, the only new triples end at the new midpoint $M$. For two retained vertices $A,B$ in order,
$ [A,B,M] = 1/2 [p_k,A,B] + 1/2 [p_(k+1), A,B]. $
The first term is positive. The second is positive unless $A=p_(k+1)$, when it vanishes. This proves the induction. Next, apply signed area with the first two arguments fixed at $p_k,p_(k+1)$ to the weighted average for $L$. The first two contributions vanish. All others are positive and there is at least one. Every point of the line has signed area zero. #h(1fr) $square.stroked$

*Checking the hypothesis.* For the viewer’s polygon take $i<j<l<n$ and set $u=(j-i)π/n$, $v=(l-j)π/n$. Expanding the coordinates from page 3 gives
$ [p_i,p_j,p_l] = frac(sin(2u)+sin(2v)-sin(2(u+v)),cos^2 (π/n))
= frac(4 sin u sin v sin(u+v),cos^2 (π/n)). $
All three angles $u,v,u+v$ lie strictly between $0$ and $π$. The numerator and denominator are positive, as required.

For the square, there is another reason no endpoint equals $L$. Starting from integers, repeated averaging gives fractions with powers of two as denominators. None can equal $1/7$.

#sub[An exact repetition for triangles]
#grid(columns:(.84fr,2.16fr),gutter:17pt,align:horizon,pic("triangle"),[
When $n=3$, the invariant gives $5L=p_k+2p_(k+1)+2p_(k+2)$. The last two terms sum to $4p_(k+4)$, so
$ p_(k+4)-L = -1/4(p_k-L), quad p_(k+8)-L = 1/16(p_k-L). $
Four steps give a half-turn and a reduction by four. Eight give an exact scaled copy on the original ray. The orange points mark $p_0,p_4,p_8$.
])


#pagebreak()
#title[The sum of the squared lengths]
Every time the window advances, the energy drops by half the square of the outgoing edge length. Summing those drops gives an exact measurement of the whole drawing.

#sub[An identity for any tail]
Let $d_k = norm(p_(k+1)-p_k)$. The energy drop from page 2 telescopes. For $r$ consecutive edges beginning with edge $m$, we have
$ sum_(k=m)^(m+r-1) d_k^2 = 2(E_m - E_(m+r)). $
Every point in the window tends to $L$, so $E_(m+r) ⟶ W norm(L)^2$. This gives
$ sum_(k=m)^∞ d_k^2 = 2(E_m-W norm(L)^2). $
The first interior stroke is edge $n-1$. Edges $0$ through $n-2$ are the first $n-1$ sides of the frame. Its closing side has no index in the walk.

#emphbox[*Theorem 4.* For a regular polygon centered at zero with circumradius $R$ and side length $s$, the new strokes satisfy
$ sum_(k=n-1)^∞ d_k^2 = 2(W-1/W)R^2 - (n-1)s^2. $]

*Proof.* Each initial norm equals $R$, so $E_0=W R^2$. Theorem 2 gives $norm(L)=R/W$. Use the identity with $m=0$ and subtract the $n-1$ initial squared lengths $s^2$. #h(1fr) $square.stroked$

#sub[An exact value for the square]
#grid(columns:(.84fr,1.6fr),gutter:20pt,align:horizon,pic("step5"),[
For this square, $R^2=2$, $s=2$ and $W=7$. The answer for the interior segments alone is
#text(14pt,fill:blue)[$ 2(7-1/7) dot 2 - 3 dot 4 = 108/7. $]
The picture shows five such segments. The fifth lands at $(-1/2,1/2)$, the midpoint of the line drawn on step two.
])

The sum of the ordinary lengths is a separate question. We can bound it by showing that after a fixed number of steps, the remaining energy decreases by a fixed fraction.

#pagebreak()
#title[Infinitely many strokes, finite ink]
For a reference point $a$, let $E_k (a)$ denote the energy computed with $p_j - a$ in place of each $p_j$. Write $D_k=E_k (L)$ for the energy measured from the limit. Expanding the squares and using $S_k=W L$ gives
$ E_k (a)=D_k+W norm(L - a)^2. $
So $L$ minimizes energy. Translation preserves the rule, giving $D_k-D_(k+1) = d_k^2 / 2$.

#emphbox[*Theorem 5.* Set $B=n-1$ and $ρ=1-1/(2n(n-1))$. For every $k≥0$,
$ D_(k+B) ≤ ρ D_k, quad norm(p_k-L) ≤ sqrt(ρ^floor(k/B) D_0). $
The remaining path after reaching $p_m$ has finite length, with
$ sum_(k=m)^∞ d_k ≤ (B sqrt(2D_m))/(1-sqrt(ρ)). $]

#sub[Contraction in blocks]
Put $Δ=D_k-D_(k+B)$. For $0≤j≤B$, apply Cauchy–Schwarz to the $j$ edges from $p_k$ to $p_(k+j)$, then use the energy drop.
$ norm(p_(k+j)-p_k)^2 ≤ j sum_(i=0)^(j-1) d_(k+i)^2 ≤ 2j Δ. $
Comparing the minimizing reference point $L$ with $p_k$ gives
$ D_k ≤ E_k (p_k) = 2 sum_(j=0)^(n-1) norm(p_(k+j)-p_k)^2 ≤ 2 n(n-1) Δ. $
Rearrangement gives the block inequality. Iterating it, using monotonicity between block boundaries and $norm(p_k-L)^2≤ D_k$, proves the endpoint bound.

#sub[Adding up the remaining ink]
Each edge satisfies $d_k ≤ sqrt(2D_k)$. Divide the tail beginning at $m$ into blocks of $B$ edges. In block $r$, starting with $r=0$, every edge has length at most $sqrt(2D_m) (sqrt(ρ))^r$. Summing this geometric bound over all blocks yields the last inequality, since $0≤ρ<1$. #h(1fr) $square.stroked$

#cap[For the viewer, the endpoint after $t$ added segments is $p_(n-1+t)$. Use $m=n-1+t$ to estimate the length still to draw. Below, each polygon has 24 new strokes.]
#v(3pt)
#grid(columns:(1fr,1fr,1fr,1fr),gutter:6pt,..(4,5,6,8).map(n=>align(center)[#pic("same"+str(n),w:62pt) #linebreak() #small[#n sides]]))

#pagebreak()
#title[Touches, crossings and area]
Fix a directed edge $e_i$ from $p_i$ to $p_(i+1)$. The spiral must return to this edge because a later stroke aims at its midpoint. Does it ever come back again?

#emphbox[*Theorem 6.* In a strictly clockwise walk the only later vertex on the line of $e_i$, after its two endpoints, is $p_(i+n)$. The interior of every later segment lies strictly to its right.]

*Proof.* Set $h_j=[p_i,p_(i+1),p_j]$. At $i$ and $i+1$ the values are zero. From $i+2$ through $i+n-1$ they are positive by Theorem 3. Signed area is affine in its last argument, so the same averaging rule applies to the heights $h_j$. Hence $h_(i+n)=0$. Every remaining height is positive, since a zero would require two consecutive earlier zeros. Induction rules this out after the first pair.

A point strictly between later adjacent vertices has positive height because at least one of their heights is positive. Thus the later strokes can touch the old edge at the shared endpoint, or arrive at and leave its midpoint. None crosses it. #h(1fr) $square.stroked$

#sub[What the colors measure]
#grid(columns:(1fr,1.94fr),gutter:17pt,align:horizon,pic("pentagon"),[
Close the current window by connecting its last vertex $C$ to its first vertex $A$. Let $B$ be its second vertex and $M$ the midpoint of $A B$. One step replaces the old corner by the edge $C M$.

The colored triangle $A M C$ has area
$ T_k = [A,M,C]/2 = [A,B,C]/4 > 0. $
Here the brackets denote *double* area. The cut removes half of the corner triangle $A B C$.
])

#sub[Accounting for every cut]
Let $A_k$ be the clockwise shoelace area of the closed window. To compute twice this area, sum $x_2 y_1 - x_1 y_2$ over its directed edges $(x_1,y_1)$ to $(x_2,y_2)$. All unchanged edges cancel in the difference between successive windows. This gives
$ A_k - A_(k+1)=T_k, quad sum_(k=0)^(m-1) T_k=A_0-A_m. $
As $m$ grows, each pair of endpoints tends to $(L,L)$, so every shoelace term tends to zero. Therefore $sum_(k=0)^∞ T_k = A_0$. For a triangle the corner triangle is the entire window. Exactly half the area remains at every step, giving $A_k = 2^(-k) A_0$.

#pagebreak()
#title[Reading the spiral backwards]
If you are handed a tiny fragment near the center with its vertices recorded exactly, how much of the original drawing can you recover?

#emphbox[*Theorem 7.* For a fixed $n$, any $n$ consecutive points in order, with their indices, uniquely determine the entire sequence.]

The forward rule supplies every later point. To go backwards, suppose the visible fragment starts at $p_(k+1)$ and ends at $p_(k+n)$. The missing point is
$ p_k = 2 p_(k+n) - p_(k+1). $
Geometrically, reflect $p_(k+1)$ through $p_(k+n)$. Repeating this recovers the original list. The argument requires exact coordinates. A digital drawing rounds its coordinates, so a magnified screenshot cannot be used for this reconstruction.

#sub[Which geometric progressions obey the rule?]
In complex coordinates try $p_k = z^k$. Substituting shows this works precisely when
$ 2 z^n = 1 + z. $
For any such root $z≠1$, Theorem 1 forces the lengths of consecutive differences to vanish. Those lengths are $abs(z)^k abs(1-z)$. If $abs(z) ≥ 1$, each length would be at least $abs(1-z)>0$. Thus every root other than $1$ lies strictly inside the unit disk.

#sub[A family of exact measurements]
The same polynomial describes arbitrary walks, even those far from geometric progressions. For each of its roots $z$ form
$ P_(k)(z) = sum_(j=0)^(n-1) z^(n-1-j) p_(k+j), quad M_(k)(z)=2P_(k)(z) - p_k. $
Shifting the index in the sum gives $P_(k+1)(z)=z P_(k)(z)+p_(k+n)-z^n p_k$. Consequently
$ M_(k+1)(z) = 2z P_(k)(z) + (1 - 2z^n)p_k = z M_(k)(z). $

#emphbox[*Theorem 8.* Each measurement has the exact evolution $M_(k)(z)=z^k M_(0)(z)$. At $z=1$ we recover the invariant $S_k$ on page 2. All other roots have modulus less than one.]

The same rule that fixes the center therefore supplies measurements that contract by an exact complex factor at every step. To see that contraction, the formula combines an entire window of points at once.

#pagebreak()

#title[The drawing in print]
#link("https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v17n08_Oct.pdf#page=17")[*Len Bos and Bill Sands, Problem 1679.*] _Crux Mathematicorum_ 17, no. 8 (October 1991), p. 238. The problem gives the same square walk in a rotated, rescaled coordinate system and asks for the limit.

#link("https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v18n08_Oct.pdf#page=27")[*Con Amore Problem Group, solution to Problem 1679.*] _Crux Mathematicorum_ 18, no. 8 (October 1992), pp. 248–250. The solution proves convergence for the square by bounding distances and uses a weighted invariant to identify the point.

The #link("https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v18n08_Oct.pdf#page=29")[*editorial note on p. 250*] gives the regular $n$-gon construction and limit. It credits Richard McIntosh and Peter Montgomery, and independently J. Chris Fisher and Robert E. Jamison. The editors ask why the point lies on the horizontal axis. Theorem 2 answers that question directly. The first vertex alone has reduced weight.

The note calls the path a _polygonal spiral_. James Stewart’s #link("https://stewartcalculus.com/data/ESSENTIAL%20CALCULUS%202e/upfiles/challenge/ess_cp_08_stu.pdf#page=3")[_Challenge Problems_, chapter 8, no. 18] also uses the square. Here “midpoint spiral” describes the rule. I found no single standard name specific to this iteration. No priority claim is made for the results in this paper.

#sub[Finding the proofs in Lean]
The project uses Lean 4.24.0 and Mathlib. All the declarations below are in the `Midpoint` namespace. Each row gives entry points for the corresponding argument.

#let row(left,right) = (
  small(left),
  [#set par(leading:3.5pt);#right]
)
#table(columns:(.95fr,2fr),inset:(x:6pt,y:6.5pt),stroke:(x:none,y:.45pt+light),
  ..row([Rule and uniqueness],[`walk_initial`, `walk_follows`, `unique`]),
  ..row([Theorem 1],[`invariant`, `energy_drop`, `gaps_vanish`, `tendsto_destination`, `segments_converge`]),
  ..row([Theorem 2 and viewer],[`regular_sum`, `regular_limit`, `offset`, `off_center`, `unit_limit`, `display_vertices`, `display_start`, `display_limit`]),
  ..row([Theorem 3],[`clockwise_windows`, `limit_side`, `line_misses`, `square_lines_miss`, `display_clockwise`, `display_lines_miss`]),
  ..row([Square and triangle],[`square_points`, `square_limit`, `square_dyadic`, `square_ne_limit`, `triangle_four`, `triangle_eight`]),
  ..row([Theorem 4],[`squared_edges`, `regular_squared_lengths`, `square_squared_lengths`]),
  ..row([Theorem 5],[`residual_block`, `geometric_rate`, `endpoint_error`, `finite_length`, `length_bound`]),
  ..row([Theorem 6 and areas],[`display_contact_iff`, `display_no_crossings`, `area_drop`, `display_total_areas`, `triangle_area_geometric`]),
  ..row([Theorems 7 and 8],[`recover_walk`, `mode_iff`, `mode_contracts`, `observable_power`, `observable_one`])
)
#cap[The formalization concerns exact mathematics. The interactive drawings use floating-point coordinates. The historical discussion is documented by the linked sources.]
