# Contact laws and sharp thresholds for sequential polygonal spirals

[Read the 15-page paper](research/contact-laws.pdf) · [Lean source](Spiral.lean) · [Axiom report](spiral-verification.txt) · [Original midpoint study](PROOFS.md)

## The experiment

Pick the starting points in order. The next point is a fraction of the way from the oldest point of the current list to the second oldest. Draw to that new point, discard the oldest and repeat.

$$p_{k+n}=(1-a_k)p_k+a_kp_{k+1},\qquad 0<a_k<1.$$

For the original square, start the list at the lower left and go clockwise. The pen begins at the lower right. A midpoint stroke first reaches the left side. The next two reach the top and right sides. The fourth reaches the midpoint of the first stroke.

![The first five square strokes](research/figures/square.svg)

Any strictly convex starting polygon in cyclic order gives the same rule for meetings. The only later strokes that touch the line of stroke $t$ are $t+1$, $t+n-1$ and $t+n$. They share the tip, arrive at the designated cut and leave that cut, respectively. The conclusion holds even if you choose a different strictly interior fraction at every step.

## Eight results and where to check them

All links refer to declarations in the `Spiral` namespace. The paper uses zero-based edge indices $i$ and one-based added stroke numbers $t$, related by $i=n-2+t$. A weakly clockwise list has nonnegative clockwise signed area for every increasing triple. This permits repeated entries and straight portions.

| Paper | What the theorem says | Lean |
| --- | --- | --- |
| 1 | For any planar seed, testing just $n-2$ heights in one window decides every future contact with the earlier line. | [local_iff](Spiral.lean#L1206) |
| 2 | The entire tail after departure has a positive minimum separation, attained in its first window. A suitable affine projection also certifies contacts in higher dimensions. | [attained_clearance](Spiral.lean#L1534), [affine_front_contact_iff](Spiral.lean#L308) |
| 3 | Weak clockwise order reduces the test to two signs. The positions of flat triples in the seed determine the indices satisfying the law, regardless of all fractions. | [two_checks](Spiral.lean#L1224), [pattern_law](Spiral.lean#L1230) |
| 4 | Under weak clockwise order the segment and line tests are equivalent. On a nonzero edge, any failure is visible for an interval of parameters at the scheduled return. | [return_interval](Spiral.lean#L1618), [clean_iff_law](Spiral.lean#L1650), [segment_iff_law](Spiral.lean#L1664) |
| 5 | For $n\ge4$ and noncollinear weakly clockwise data, the sharp threshold is $T=(n-2)^2$. Failure at edge $T-1$ occurs precisely when all entries from the third onward coincide. Distinct seeds have sharp threshold $T-1$. | [sharp_threshold](Spiral.lean#L1258), [last_iff](Spiral.lean#L1380), [distinct_threshold](Spiral.lean#L1511), [pen_threshold](Spiral.lean#L1295) |
| 6 | Suppose each weight in the mixture is at least $\delta>0$. The first guaranteed diameter decrease for arbitrary nonconstant seeds occurs at $B=\lfloor(n-1)^2/2\rfloor+1$, with exact worst-case factor $1-\delta^{\lfloor n/2\rfloor}$. | [window_contraction](Spiral.lean#L1901), [mixing_factor_optimal](Spiral.lean#L2085), [mixing_span_optimal](Spiral.lean#L2121), [uniform_length_decay](Spiral.lean#L1977) |
| 7 | If the fractions have finite sum, convergence requires a constant seed. In a complete space a nonconstant seed has infinite path length. | [summable_limit_iff](Spiral.lean#L927), [infinite_length](Spiral.lean#L961) |
| 8 | With summable fractions, every strictly clockwise seed approaches a strictly clockwise limiting polygon in cyclic order. | [limiting_polygon](Spiral.lean#L1109), [square example](Spiral.lean#L1186) |

![The same square with midpoints and geometrically decreasing fractions](research/figures/limits.svg)

The square with midpoints tends to $(1/7,1/7)$. With fractions $1/16,1/32,1/64,\ldots$ the four subsequences of vertices approach four distinct corners. Both walks have the same contact indices.

## Reproduce the work

The repository pins Lean 4.24.0 and Mathlib. From the project root, with Elan installed, run

```sh
lake exe cache get $(awk '/^import Mathlib\./{print $2}' Midpoint.lean | sort -u)
lake build
lake env lean Audit.lean
lake env lean SpiralAudit.lean
```

The [original audit](verification.txt) covers 89 public theorems. The [extension audit](spiral-verification.txt) covers 114 more. Every listed dependency is one of `propext`, `Classical.choice` and `Quot.sound`. The paper uses ordinary mathematical arguments alongside these formal statements. The bibliography, diagrams and searches for related work are separate from formal verification.

Run `python3 tests/sharp.py` for independent examples with exact rational arithmetic. These include the two sharp delay families through 12 sides and both diameter examples through 20 entries. The illustrations are included as SVGs. To regenerate them and typeset the paper, run

```sh
python3 research/figures.py
typst compile research/main.typ research/contact-laws.pdf
```

The examples and figures use only the Python standard library. The PDF was typeset with Typst 0.15.1. Font substitution can affect pagination.

## Historical scope

The [1992 solution and editorial discussion](https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v18n08_Oct.pdf#page=27) already cover the square limit and generalizations. The mixing time in Theorem 6 agrees with [Akelbek and Kirkland, Theorem 3.18](https://mural.maynoothuniversity.ie/id/eprint/2060/1/SK_coefficients.pdf#page=20). The present argument also gives the sharp contraction factor for varying weights.

The two-stroke test, sharp delay and equality case, and sharp variable-weight factor are candidates for further literature review. The search did not establish priority. Only a [bibliographic record and abstract](https://www.fachportal-paedagogik.de/literatur/vollanzeige.html?FId=2313394) were available for Janous's 1994 paper. See page 15 for the source list and a remaining question.
