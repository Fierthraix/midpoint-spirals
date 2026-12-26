# Sequential midpoint walks in Lean 4

The core result is `Midpoint.tendsto_destination` in `Midpoint.lean`. It holds in every real inner product space, including the complex plane viewed as a real plane. The initial list may be irregular or degenerate. Lean also covers n = 2, although the geometric construction uses n ≥ 3.

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan) and run these commands in the directory containing this file. The toolchain and dependency revisions are pinned. The first run needs network access and several gigabytes of free space.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command downloads precompiled mathlib modules. To download only the dependencies of this project, replace it with the following command.

```sh
lake exe cache get $(awk '/^import Mathlib\./{print $2}' *.lean | sort -u)
```

## Indexing and proof map

All names below are in the namespace `Midpoint`. The initial vertices have indices 0 through n−1. Edge k connects p(k) to p(k+1). Consequently the first new edge has index n−1 and the first new endpoint has index n.

| Declaration | What it checks |
| --- | --- |
| `walk`, `walk_initial`, `walk_follows`, `unique` | Existence and uniqueness given the first n points |
| `invariant` | The weighted vector sum with weights 1,2,…,2 is constant |
| `energy_nonneg`, `energy_drop` | The weighted sum of squared norms is nonnegative and loses exactly half the outgoing squared edge length |
| `energy_converges`, `edges_vanish`, `gaps_vanish` | Each fixed index gap tends to zero |
| `error_identity`, `tendsto_destination` | The walk converges to its initial weighted average |
| `tendsto_centered` | For zero centroid, the limit is −p(0)/(2n−1) |
| `segments_converge` | Every sufficiently late segment lies wholly inside any given ball about the limit |
| `squared_partial`, `energy_limit`, `squared_edges` | Exact finite and infinite sums of squared edge lengths beginning at any edge |
| `walk_limit` | Direct convergence formula using only the supplied seed function |
| `regular_limit`, `offset`, `off_center` | The limit for regular seeds, its distance and its noncoincidence with the center |
| `display_vertices`, `display_start`, `display_limit` | Cartesian formulas used for regular polygons with a horizontal base at y = −1 |
| `regular_squared_lengths` | Total squared length of the newly drawn edges of a regular seed |
| `clockwise_windows`, `limit_side`, `line_misses` | For a strictly clockwise convex seed, the limit stays on one side of every edge and off each supporting line |
| `square_lines_miss` | No straight line extending a segment of the square walk passes through its limit |
| `display_clockwise`, `display_lines_miss` | The strict orientation test holds at all orders used by the viewer. No supporting line goes through the limit. |
| `triangle_four`, `triangle_eight` | Exact scaling after four and eight steps of a triangular walk |
| `square_points`, `square_limit`, `square_squared_lengths` | The drawn example, limit (1/7, 1/7), and sum of squared new edge lengths 108/7 |
| `square_dyadic`, `square_ne_limit` | No finite endpoint in this square equals the limiting point |
| `geometric_rate`, `endpoint_error` | A quantitative estimate for every seed |
| `finite_length`, `length_bound` | Convergence and upper bound for the sum of ordinary edge lengths |
| `vertex_contact`, `display_no_crossings`, `display_contact_iff` | A precise classification of all later contacts with a given stroke |
| `cut_area_formula`, `area_drop`, `display_total_areas` | The positive area losses sum to the initial shoelace area |
| `triangle_area_half`, `triangle_area_geometric` | Each triangular step halves the remaining area |
| `recover_vertex`, `recover_walk` | A known indexed window recovers the entire exact walk |
| `mode_iff`, `mode_contracts` | Characteristic equation and the strict modulus bound for nonconstant modes |
| `observable_step`, `observable_power`, `observable_one` | For each characteristic root the corresponding window sum evolves geometrically |

## Reading the proof

The proof is one Lean file so it can be checked in a single pass. The sections cover the general recurrence, the regular polygon and the viewer’s coordinates, orientation, examples, length bounds, contacts, area, reversibility, and complex modes. The function `area` is signed double area. `windowArea` and `cutArea` use ordinary area units with clockwise sign.

The file `Audit.lean` lists all public theorems and asks Lean to print their axiom dependencies. The project uses the standard Lean foundations of propositional extensionality, classical choice, and quotient soundness. The archived verification report provides the dependency listing. The proof makes no assumptions about the accuracy of a rendered picture.
