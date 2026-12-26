# Midpoint spirals

Start at the lower right of a square. Draw to the midpoint of the left side, then the top, then the right. The fourth stroke lands halfway along the very first stroke. Keep taking midpoints of older segments, in order.

<p align="center"><img src="paper/figures/square.svg" width="235" alt="Square walk with orange limit point and a cross at the origin"> &nbsp; <img src="paper/figures/pentagon.svg" width="235" alt="Pentagon walk"> &nbsp; <img src="paper/figures/walk8.svg" width="235" alt="Octagon walk"></p>

[Illustrated paper](paper/midpoint-spirals.pdf) · [Lean proofs](Midpoint.lean) · [Proof guide](PROOFS.md) · [Offline viewer](viewer/index.html)

## Which strokes can ever meet?

[Contact laws and sharp thresholds for sequential polygonal spirals](research/contact-laws.pdf) · [Research guide](RESEARCH.md) · [Lean proofs](Spiral.lean)

Choose any strictly convex polygon in cyclic order. Each time the pen returns to an old stroke, choose any point strictly between its ends. You can change that choice at every step. The line through stroke 1 meets exactly three later strokes, numbered 2, $n$ and $n+1$. The same rule holds after any starting stroke. For the original square that means 2, 4 and 5.

The second paper also treats repeated points and straight sides, gives an exact test on the two strokes at the return, and proves optimal waiting times. It shows how one square can give either a finite path length and one limit or infinite length and four limiting vertices, with the same list of contacts.

## Why the limit is off center

Number the vertices clockwise from the lower left. For the square they are $(-1,-1), (-1,1), (1,1), (1,-1)$. Each subsequent point satisfies

$$2p_{k+n}=p_k+p_{k+1}.$$

The weighted average in any window of $n$ consecutive points stays constant. Its first point has weight one and every other point has weight two. All the points converge to this average.

$$L=\frac{2\sum_{j=0}^{n-1}p_j-p_0}{2n-1}.$$

For a regular polygon centered at zero this is $-p_0/(2n-1)$. For the square above it is **(1/7, 1/7)**.

The paper also studies midpoint contacts, the areas of the cut triangles, the finite length of the infinite path, exact scaling for triangles, reversibility, and the characteristic equation.

## Explore

Download or clone this repository and open `viewer/index.html` locally. No installation is needed. Try 4 sides, 4 iterations, and **Highlight last step**. The target turns orange. Switch to a triangle and compare points eight steps apart. The number fields accept 3–10,000 sides and 0–100,000 added segments. Export SVG saves the complete drawing at the selected iteration.

The viewer uses floating-point numbers. Small details can round away, and it skips strokes once a whole window is below the display threshold. It calculates the limit directly from the formula. The formal results apply to exact coordinates.

## Verify

With Lean managed by Elan, run these commands in the repository root.

```sh
lake exe cache get $(awk '/^import Mathlib\./{print $2}' Midpoint.lean | sort -u)
lake build
lake env lean Audit.lean
lake env lean SpiralAudit.lean
```

The Lean toolchain and Mathlib revision are pinned. [PROOFS.md](PROOFS.md) maps the main results to declarations. [RESEARCH.md](RESEARCH.md) covers the variable-ratio extension. The [first audit](Audit.lean) and [second audit](SpiralAudit.lean) report the axiom dependencies of the public theorems.

To run the numerical smoke tests, use `node tests/check.cjs` with Node.js 20 or later. To regenerate the paper, run `typst compile paper/main.typ midpoint-spirals.pdf`. The figures are included. Regenerate them with `python3 paper/figures.py`. The original PDF was typeset with Typst 0.15.1. Font substitutions can affect the layout.

## Prior work

Len Bos and Bill Sands posed the [square problem in 1991](https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v17n08_Oct.pdf#page=17). The [1992 solution and editorial discussion](https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v18n08_Oct.pdf#page=27) in *Crux Mathematicorum* include the [regular polygon generalization](https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v18n08_Oct.pdf#page=29). “Midpoint spiral” here is a descriptive name for that sequential rule.

## Formalization and credits

The complete development is in [Midpoint.lean](Midpoint.lean) and [Spiral.lean](Spiral.lean). Import `Spiral` for both. The two audit files are separate checks. The [formalization record](formalization.yaml) lists the main results, sources and proof provenance.

Fierthraix supplied the drawing rule, the square example and the research questions. OpenAI Codex developed the proofs, formalization and exposition. The code was checked with Lean 4.24.0 and the pinned Mathlib revision. The papers are preprints. Independent peer review and publication priority remain open.

The [MIT license](LICENSE) covers the Lean source and build files. The papers, figures and offline viewer are outside the scope of this license.
