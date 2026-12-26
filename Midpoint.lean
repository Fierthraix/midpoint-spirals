import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Real.Sqrt

/-!
# Sequential midpoint walks

The initial vertices are indexed 0, …, n−1. The first new segment starts at
p (n−1) and ends at the midpoint of the edge p 0, p 1. The same recurrence
applies even after the initial list has been exhausted.
-/

noncomputable section
open Finset Filter Topology

namespace Midpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {p : ℕ → E}

/-- The defining rule, with one new endpoint per step. -/
def Follows (n : ℕ) (p : ℕ → E) : Prop :=
  ∀ k : ℕ, p (k + n) = (2 : ℝ)⁻¹ • (p k + p (k + 1))

/-- The sequence generated from initial points encoded as a function.
Only the values at indices less than n are consulted. -/
def walk (n : ℕ) (hn : 2 ≤ n) (v : ℕ → E) (j : ℕ) : E :=
  if _h : j < n then v j
  else (2 : ℝ)⁻¹ • (walk n hn v (j - n) + walk n hn v (j - n + 1))
termination_by j
decreasing_by all_goals omega

theorem walk_initial (hn : 2 ≤ n) (v : ℕ → E) {i : ℕ} (hi : i < n) :
    walk n hn v i = v i := by
  rw [walk, dif_pos hi]

theorem walk_follows (hn : 2 ≤ n) (v : ℕ → E) : Follows n (walk n hn v) := by
  intro k
  rw [walk, dif_neg (by omega), Nat.add_sub_cancel]

/-- Changing only the unused seed entries does not affect the walk. -/
theorem unique (hn : 2 ≤ n) (hp : Follows n p) {q : ℕ → E} (hq : Follows n q)
    (same : ∀ i < n, p i = q i) : p = q := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < n
    · exact same i hi
    · have he : i = i - n + n := by omega
      calc
        p i = p (i - n + n) := congrArg p he
        _ = q (i - n + n) := by
          rw [hp (i - n), hq (i - n), ih (i - n) (by omega), ih (i - n + 1) (by omega)]
        _ = q i := congrArg q he.symm

private theorem shift {G : Type*} [AddCommGroup G] (f : ℕ → G) (k m : ℕ) :
    (∑ i ∈ range m, f (k + 1 + i)) = (∑ i ∈ range m, f (k + i)) + f (k + m) - f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih, show k + 1 + m = k + (m + 1) by omega]
    abel

/-- The first member of the window has weight 1 and the others have weight 2. -/
def weighted (n : ℕ) (p : ℕ → E) (k : ℕ) : E :=
  (2 : ℝ) • (∑ i ∈ range n, p (k + i)) - p k

theorem invariant (hp : Follows n p) (k : ℕ) : weighted n p k = weighted n p 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans ?_ ih
    unfold weighted
    rw [shift p k n, hp k]
    module

/-- Weighted energy with respect to the origin. -/
def energy (n : ℕ) (p : ℕ → E) (k : ℕ) : ℝ :=
  2 * (∑ i ∈ range n, ‖p (k + i)‖ ^ 2) - ‖p k‖ ^ 2

omit [InnerProductSpace ℝ E] in
theorem energy_nonneg (hn : 2 ≤ n) (p : ℕ → E) (k : ℕ) : 0 ≤ energy n p k := by
  have h := single_le_sum (f := fun i => ‖p (k+i)‖ ^ 2) (s := range n)
    (fun i _ => sq_nonneg _) (mem_range.mpr (show 0 < n by omega))
  simp only [Nat.add_zero] at h
  unfold energy
  linarith [sq_nonneg ‖p k‖]

/-- Exactly half the squared old edge length is lost at each step. -/
theorem energy_drop (hp : Follows n p) (k : ℕ) :
    energy n p k - energy n p (k+1) = ‖p k - p (k+1)‖ ^ 2 / 2 := by
  have h := parallelogram_law_with_norm ℝ (p k) (p (k+1))
  unfold energy
  rw [shift (fun i => ‖p i‖ ^ 2) k n]
  simp only [hp k, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [← pow_two] at h
  rw [show ‖p k - p (k+1)‖ ^ 2 = 2 * (‖p k‖ ^ 2 + ‖p (k+1)‖ ^ 2) -
      ‖p k + p (k+1)‖ ^ 2 by linarith only [h]]
  ring

/-- The energy is decreasing and bounded below, so it has a limit. -/
theorem energy_converges (hn : 2 ≤ n) (hp : Follows n p) :
    Tendsto (energy n p) atTop (𝓝 (⨅ k, energy n p k)) := by
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro k
    linarith [energy_drop hp k, sq_nonneg ‖p k - p (k+1)‖]
  · exact ⟨0, Set.forall_mem_range.mpr (energy_nonneg hn p)⟩

theorem edges_vanish (hn : 2 ≤ n) (hp : Follows n p) :
    Tendsto (fun k => p k - p (k+1)) atTop (𝓝 0) := by
  have h := energy_converges hn hp
  have hd := (h.sub (h.comp (tendsto_add_atTop_nat 1))).const_mul 2
  simp only [Function.comp_def, energy_drop hp, sub_self, mul_zero,
    mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hd
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hd.sqrt

/-- Any two points with a fixed index separation become arbitrarily close. -/
theorem gaps_vanish (hn : 2 ≤ n) (hp : Follows n p) (i : ℕ) :
    Tendsto (fun k => p k - p (k+i)) atTop (𝓝 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ih.add ((edges_vanish hn hp).comp (tendsto_add_atTop_nat i))
    simpa only [Function.comp_def, sub_add_sub_cancel, add_zero, Nat.add_assoc] using h

/-- The closed form for the destination, no regularity hypothesis needed. -/
def destination (n : ℕ) (p : ℕ → E) : E :=
  (2 * (n : ℝ) - 1)⁻¹ • weighted n p 0

/-- The difference between the endpoint and the destination is a weighted
sum of the gaps within the window. -/
theorem error_identity (hn : 2 ≤ n) (hp : Follows n p) (k : ℕ) :
    p k - destination n p =
      (2 * (n : ℝ) - 1)⁻¹ • ((2 : ℝ) • ∑ i ∈ range n, (p k - p (k+i))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  unfold destination
  rw [← invariant hp k, weighted, sum_sub_distrib, sum_const, card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ n (p k)]
  calc
    _ = (2 * (n : ℝ) - 1)⁻¹ • ((2 * (n : ℝ) - 1) • p k -
        ((2 : ℝ) • (∑ i ∈ range n, p (k+i)) - p k)) := by
          conv_rhs => rw [smul_sub, inv_smul_smul₀ hne]
    _ = _ := by congr 1; module

theorem tendsto_destination (hn : 2 ≤ n) (hp : Follows n p) :
    Tendsto p atTop (𝓝 (destination n p)) := by
  have h : Tendsto (fun k => ∑ i ∈ range n, (p k - p (k+i))) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum (range n) (fun i _ => gaps_vanish hn hp i)
  have h' := (h.const_smul (2 : ℝ)).const_smul (2 * (n : ℝ) - 1)⁻¹
  rw [← tendsto_sub_nhds_zero_iff]
  simpa only [smul_zero, error_identity hn hp] using h'

/-- Closed form in terms of the supplied initial list alone. -/
theorem walk_limit (hn : 2 ≤ n) (v : ℕ → E) :
    Tendsto (walk n hn v) atTop
      (𝓝 ((2 * (n : ℝ) - 1)⁻¹ • ((2 : ℝ) • (∑ i ∈ range n, v i) - v 0))) := by
  have h := tendsto_destination hn (walk_follows hn v)
  have hs : (∑ i ∈ range n, walk n hn v i) = ∑ i ∈ range n, v i :=
    sum_congr rfl (fun _ hi => walk_initial hn v (mem_range.mp hi))
  simpa only [destination, weighted, zero_add, hs,
    walk_initial hn v (show 0 < n by omega)] using h

/-- In particular, the limit for any seed of centroid zero lies directly
opposite the first seed point. -/
theorem tendsto_centered (hn : 2 ≤ n) (hp : Follows n p)
    (hs : ∑ i ∈ range n, p i = 0) :
    Tendsto p atTop (𝓝 ((2 * (n : ℝ) - 1)⁻¹ • (-p 0))) := by
  simpa only [destination, weighted, zero_add, hs, smul_zero, zero_sub] using
    tendsto_destination hn hp

/-- Exact telescoping formula for a finite sequence of edges starting at m. -/
theorem squared_partial (hp : Follows n p) (m r : ℕ) :
    ∑ k ∈ range r, ‖p (m+k) - p (m+k+1)‖ ^ 2 = 2 * (energy n p m - energy n p (m+r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, show m+r.succ = m+r+1 by omega]
    linarith [energy_drop hp (m+r)]

/-- The residual energy is the total weight times the squared distance
of the limit from the origin. -/
theorem energy_limit (hn : 2 ≤ n) (hp : Follows n p) :
    Tendsto (energy n p) atTop (𝓝 ((2 * (n : ℝ) - 1) * ‖destination n p‖ ^ 2)) := by
  have ht := (tendsto_destination hn hp).norm.pow 2
  have hw := tendsto_finset_sum (range n) (fun i _ => ht.comp (tendsto_add_atTop_nat i))
  have h := (hw.const_mul 2).sub ht
  simp only [Function.comp_def, sum_const, card_range, nsmul_eq_mul] at h
  rw [sub_mul, one_mul, mul_assoc]
  exact h

/-- Total squared length of the tail beginning at vertex m. Taking m = n−1
excludes all the seed edges, leaving exactly the newly drawn segments. -/
theorem squared_edges (hn : 2 ≤ n) (hp : Follows n p) (m : ℕ) :
    HasSum (fun k => ‖p (m+k) - p (m+k+1)‖ ^ 2)
      (2 * (energy n p m - (2 * (n : ℝ) - 1) * ‖destination n p‖ ^ 2)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _]
  simp only [squared_partial hp]
  have h := (energy_limit hn hp).comp (tendsto_add_atTop_nat m)
  simpa only [Function.comp_def, add_comm m] using (h.const_sub (energy n p m)).const_mul 2

/-- A point of the edge from p k to p (k+1), parametrized by t ∈ [0,1]. -/
def segmentPoint (p : ℕ → E) (k : ℕ) (t : ℝ) : E :=
  (1 - t) • p k + t • p (k+1)

/-- Every sufficiently late segment lies entirely inside any prescribed
open ball around the destination. The index bound is independent of t. -/
theorem segments_converge (hn : 2 ≤ n) (hp : Follows n p) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (segmentPoint p k t) (destination n p) < ε := by
  have h := tendsto_destination hn hp
  filter_upwards [Metric.tendsto_nhds.mp h ε hε,
    Metric.tendsto_nhds.mp (h.comp (tendsto_add_atTop_nat 1)) ε hε] with k ha hb
  intro t ht
  set d := destination n p
  change dist (p (k+1)) d < ε at hb
  rw [dist_eq_norm] at ha hb ⊢
  rw [show segmentPoint p k t - d = (1 - t) • (p k - d) + t • (p (k+1) - d) by
    unfold segmentPoint; module]
  apply lt_of_le_of_lt (norm_add_le _ _)
  have h₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg ht.1]
  set r := max ‖p k - d‖ ‖p (k+1) - d‖
  calc
    _ ≤ (1 - t) * r + t * r := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
    _ = r := by ring
    _ < ε := max_lt ha hb

end Midpoint
end

/-!
# Rotations, regular polygons and normalization

Complex numbers are the plane with its usual real inner product.
For a center b and initial radius vector a the seed points are b + a q^j.
The positive and negative one-step rotations are both covered.
-/

noncomputable section
open Finset Filter Topology
namespace Midpoint

variable {n : ℕ} {q : ℂ}

/-- Rotate clockwise by one nth of a turn. -/
def turn (n : ℕ) : ℂ := (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹

theorem turn_primitive (hn : 3 ≤ n) : IsPrimitiveRoot (turn n) n :=
  (Complex.isPrimitiveRoot_exp n (by omega)).inv

/-- A walk on an ordered regular seed. The theory also applies to any other
primitive step, including the star-polygon orders. -/
def regular (hn : 3 ≤ n) (b a q : ℂ) : ℕ → ℂ :=
  walk n (by omega) (fun i => b + a * q ^ i)

theorem regular_initial (hn : 3 ≤ n) (b a q : ℂ) {i : ℕ} (hi : i < n) :
    regular hn b a q i = b + a * q ^ i := walk_initial _ _ hi

theorem regular_rule (hn : 3 ≤ n) (b a q : ℂ) : Follows n (regular hn b a q) :=
  walk_follows _ _

theorem regular_distinct (hn : 3 ≤ n) (b a : ℂ) (ha : a ≠ 0)
    (hq : IsPrimitiveRoot q n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (he : regular hn b a q i = regular hn b a q j) : i = j := by
  rw [regular_initial hn b a q hi, regular_initial hn b a q hj] at he
  exact hq.pow_inj hi hj (mul_left_cancel₀ ha (add_left_cancel he))

theorem regular_radius (hn : 3 ≤ n) (b a : ℂ) (hq : IsPrimitiveRoot q n)
    {j : ℕ} (hj : j < n) : dist (regular hn b a q j) b = ‖a‖ := by
  rw [dist_eq_norm, regular_initial hn b a q hj, add_sub_cancel_left, norm_mul, norm_pow,
    hq.norm'_eq_one (by omega), one_pow, mul_one]

theorem regular_sum (hn : 3 ≤ n) (b a : ℂ) (hq : IsPrimitiveRoot q n) :
    ∑ i ∈ range n, regular hn b a q i = (n : ℝ) • b := by
  calc
    _ = ∑ i ∈ range n, (b + a * q ^ i) :=
      sum_congr rfl fun i hi => regular_initial hn b a q (mem_range.mp hi)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, hq.geom_sum_eq_zero (by omega), mul_zero, add_zero,
          sum_const, card_range, Nat.cast_smul_eq_nsmul]

/-- The limit depends on the initial radius vector, not on the direction
chosen to traverse the other vertices. -/
theorem regular_destination (hn : 3 ≤ n) (b a : ℂ) (hq : IsPrimitiveRoot q n) :
    destination n (regular hn b a q) = b - (2 * (n : ℝ) - 1)⁻¹ • a := by
  have hr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  simp only [destination, weighted, zero_add, regular_sum hn b a hq]
  rw [regular_initial hn b a q (by omega : 0 < n), pow_zero, mul_one]
  rw [show (2 : ℝ) • ((n : ℝ) • b) - (b + a) =
      (2 * (n : ℝ) - 1) • b - a by module]
  rw [smul_sub, inv_smul_smul₀ hw]

theorem regular_limit (hn : 3 ≤ n) (b a : ℂ) (hq : IsPrimitiveRoot q n) :
    Tendsto (regular hn b a q) atTop (𝓝 (b - (2 * (n : ℝ) - 1)⁻¹ • a)) := by
  rw [← regular_destination hn b a hq]
  exact tendsto_destination (by omega) (regular_rule hn b a q)

theorem offset (hn : 3 ≤ n) (b a : ℂ) (hq : IsPrimitiveRoot q n) :
    dist (destination n (regular hn b a q)) b = ‖a‖ / (2 * (n : ℝ) - 1) := by
  have hr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [regular_destination hn b a hq, dist_eq_norm, sub_right_comm, sub_self,
      zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
  ring

theorem off_center (hn : 3 ≤ n) (b a : ℂ) (ha : a ≠ 0) (hq : IsPrimitiveRoot q n) :
    destination n (regular hn b a q) ≠ b := by
  have hr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply dist_pos.mp
  rw [offset hn b a hq]
  exact div_pos (norm_pos_iff.mpr ha) (by linarith)

/-- Coordinates used by the explorer. The first seed lies on y = −1. -/
def first (n : ℕ) : ℂ := ⟨-Real.tan (Real.pi / n), -1⟩

def displayWalk (hn : 3 ≤ n) : ℕ → ℂ := regular hn 0 (first n) (turn n)

theorem display_limit (hn : 3 ≤ n) :
    Tendsto (displayWalk hn) atTop
      (𝓝 (⟨Real.tan (Real.pi / n) / (2 * (n : ℝ) - 1),
          1 / (2 * (n : ℝ) - 1)⟩ : ℂ)) := by
  have e : (0 : ℂ) - (2 * (n : ℝ) - 1)⁻¹ • first n =
      ⟨Real.tan (Real.pi / n) / (2 * (n : ℝ) - 1), 1 / (2 * (n : ℝ) - 1)⟩ := by
    apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, first] <;> ring
  rw [← e]
  exact regular_limit hn 0 (first n) (turn_primitive hn)

theorem display_off_center (hn : 3 ≤ n) :
    destination n (displayWalk hn) ≠ 0 := by
  apply off_center hn 0 (first n) _ (turn_primitive hn)
  intro he
  have he' := congrArg Complex.im he
  norm_num [first] at he'

/-- The unit-radius convention from the 1992 note. -/
theorem unit_limit (hn : 3 ≤ n) :
    Tendsto (regular hn 0 1 (Complex.exp (2 * Real.pi * Complex.I / n))) atTop
      (𝓝 (⟨-1 / (2 * (n : ℝ) - 1), 0⟩ : ℂ)) := by
  have h := regular_limit hn 0 1 (Complex.isPrimitiveRoot_exp n (by omega))
  have e : (0 : ℂ) - (2 * (n : ℝ) - 1)⁻¹ • (1 : ℂ) =
      ⟨-1 / (2 * (n : ℝ) - 1), 0⟩ := by
    apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.one_re, Complex.one_im] <;> ring
  rw [e] at h
  exact h

/-- The divisor in the drawing coordinates is positive for every n ≥ 3. -/
theorem half_angle_cos (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / n) := by
  have hr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · exact lt_trans (by linarith [Real.pi_pos]) (div_pos Real.pi_pos hn0)
  · rw [div_lt_iff₀ hn0]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hr)]

/-- Exact real coordinate formula evaluated by the viewer for each seed. -/
theorem display_vertices (hn : 3 ≤ n) {j : ℕ} (hj : j < n) :
    displayWalk hn j =
      ⟨-Real.sin ((2 * (j : ℝ) + 1) * (Real.pi / n)) / Real.cos (Real.pi / n),
       -Real.cos ((2 * (j : ℝ) + 1) * (Real.pi / n)) / Real.cos (Real.pi / n)⟩ := by
  have hc := (half_angle_cos hn).ne'
  have et : (turn n) ^ j =
      Complex.exp (((-(2 * (j : ℝ) * (Real.pi / n)) : ℝ) : ℂ) * Complex.I) := by
    rw [turn, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold displayWalk
  rw [regular_initial hn 0 _ _ hj, zero_add, et, add_mul, one_mul]
  apply Complex.ext <;>
    simp only [first, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg, Real.sin_add, Real.cos_add,
      Real.tan_eq_sin_div_cos] <;> field_simp <;> ring

/-- The final seed (the pen's starting point) is the right end of the base. -/
theorem display_start (hn : 3 ≤ n) :
    displayWalk hn (n-1) = ⟨Real.tan (Real.pi / n), -1⟩ := by
  have hr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hc := (half_angle_cos hn).ne'
  rw [display_vertices hn (by omega : n-1 < n), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [show (2 * ((n : ℝ) - 1) + 1) * (Real.pi / n) =
      2 * Real.pi - Real.pi / n by field_simp; ring]
  rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_neg, Real.tan_eq_sin_div_cos,
      neg_div, div_self hc]

/-- Common length of the initial edges. -/
def seedSide (a q : ℂ) : ℝ := ‖a * (1 - q)‖

theorem seed_edge (hn : 3 ≤ n) (a : ℂ) (hq : IsPrimitiveRoot q n)
    {i : ℕ} (hi : i < n - 1) :
    ‖regular hn 0 a q i - regular hn 0 a q (i+1)‖ = seedSide a q := by
  rw [regular_initial hn 0 a q (by omega : i < n),
    regular_initial hn 0 a q (by omega : i+1 < n), pow_succ]
  rw [show (0 : ℂ) + a * q ^ i - (0 + a * (q ^ i * q)) =
      a * (1 - q) * q ^ i by ring, norm_mul, norm_pow, hq.norm'_eq_one (by omega),
      one_pow, mul_one]
  rfl

theorem initial_energy (hn : 3 ≤ n) (a : ℂ) (hq : IsPrimitiveRoot q n) :
    energy n (regular hn 0 a q) 0 = (2 * (n : ℝ) - 1) * ‖a‖ ^ 2 := by
  have h (i : ℕ) (hi : i < n) : ‖regular hn 0 a q i‖ = ‖a‖ := by
    simpa only [dist_zero_right] using regular_radius hn 0 a hq hi
  simp only [energy, zero_add]
  rw [sum_congr (s₁ := range n) (g := fun _ => ‖a‖ ^ 2) rfl
    (fun i hi => congrArg (fun x : ℝ => x ^ 2) (h i (mem_range.mp hi))),
    sum_const, card_range, nsmul_eq_mul, h 0 (by omega)]
  ring

/-- A closed formula involving only circumradius, side length and n, for
the sum over all the added segments (the outer boundary is excluded). -/
theorem regular_squared_lengths (hn : 3 ≤ n) (a : ℂ) (hq : IsPrimitiveRoot q n) :
    HasSum (fun k : ℕ =>
      ‖regular hn 0 a q (n-1+k) - regular hn 0 a q (n-1+k+1)‖ ^ 2)
      (2 * ((2 * (n : ℝ) - 1) - 1 / (2 * (n : ℝ) - 1)) * ‖a‖ ^ 2 -
        ((n : ℝ) - 1) * seedSide a q ^ 2) := by
  have hr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hp := regular_rule hn 0 a q
  have hd := offset hn 0 a hq
  rw [dist_zero_right] at hd
  have he := squared_partial hp 0 (n-1)
  simp only [zero_add] at he
  have hs : ∑ i ∈ range (n-1), ‖regular hn 0 a q i - regular hn 0 a q (i+1)‖ ^ 2 =
      ((n : ℝ) - 1) * seedSide a q ^ 2 := by
    calc
      _ = ∑ _i ∈ range (n-1), seedSide a q ^ 2 :=
        sum_congr rfl fun i hi => congrArg (fun x : ℝ => x ^ 2) (seed_edge hn a hq (mem_range.mp hi))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hs, initial_energy hn a hq] at he
  have htail := squared_edges (by omega : 2 ≤ n) hp (n-1)
  rw [hd] at htail
  rw [show 2 * ((2 * (n : ℝ) - 1) - 1 / (2 * (n : ℝ) - 1)) * ‖a‖ ^ 2 -
      ((n : ℝ) - 1) * seedSide a q ^ 2 =
      2 * (energy n (regular hn 0 a q) (n-1) -
       (2 * (n : ℝ) - 1) * (‖a‖ / (2 * (n : ℝ) - 1)) ^ 2) by
        rw [he]; field_simp; ring]
  exact htail

end Midpoint
end

/-!
# Which side of the line contains the limit?
Positive signed areas here mean clockwise orientation.
-/

noncomputable section
open Finset
namespace Midpoint

/-- Signed area of a parallelogram, positive in the clockwise convention. -/
def wedge (u : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun v := u.im * v.re - u.re * v.im
  map_add' v w := by simp [mul_add]; ring
  map_smul' t v := by simp [smul_eq_mul]; ring

def area (a b c : ℂ) : ℝ := wedge (b-a) (c-a)

/-- Every triple of distinct points in increasing order in this window
has positive clockwise signed area. -/
def Clockwise (n : ℕ) (p : ℕ → ℂ) (k : ℕ) : Prop :=
  ∀ i j l : ℕ, k ≤ i → i < j → j < l → l < k + n → 0 < area (p i) (p j) (p l)

variable {p : ℕ → ℂ} {n : ℕ}

private theorem cyclic_area (a b c : ℂ) : area a b c = area c a b := by
  simp [area, wedge]
  ring

private theorem flat (a b : ℂ) : area a b b = 0 := by
  simp [area, wedge, mul_comm]

private theorem mean_area (a b u v : ℂ) :
    area a b ((2 : ℝ)⁻¹ • (u + v)) = (area a b u + area a b v) / 2 := by
  unfold area
  rw [show (2 : ℝ)⁻¹ • (u + v) - a = (2 : ℝ)⁻¹ • ((u-a)+(v-a)) by module]
  rw [map_smul, map_add, smul_eq_mul]
  ring

theorem clockwise_windows (hp : Follows n p) (h : Clockwise n p 0) (k : ℕ) :
    Clockwise n p k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i j l hi hj hl hlt
    by_cases hold : l < k + n
    · exact ih i j l (by omega) hj hl hold
    have he : l = k+n := by omega
    rw [he, hp k, mean_area, cyclic_area (p i) (p j) (p k),
        cyclic_area (p i) (p j) (p (k+1))]
    have ha := ih k i j le_rfl (by omega) hj (by omega)
    have hb : 0 ≤ area (p (k+1)) (p i) (p j) := by
      by_cases hi' : i = k+1
      · rw [hi']
        simp [area, wedge]
      exact (ih (k+1) i j (by omega) (by omega) hj (by omega)).le
    exact div_pos (add_pos_of_pos_of_nonneg ha hb) (by norm_num)

/-- L lies strictly to the right of each directed edge. -/
theorem limit_side (hn : 3 ≤ n) (hp : Follows n p) (h : Clockwise n p 0) (k : ℕ) :
    0 < area (p k) (p (k+1)) (destination n p) := by
  have hs := clockwise_windows hp h k
  have hr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < ∑ i ∈ range n, area (p k) (p (k+1)) (p (k+i)) := by
    apply sum_pos'
    · intro i hi
      have lt := mem_range.mp hi
      by_cases h0 : i = 0
      · simp [h0, area]
      by_cases h1 : i = 1
      · rw [h1, flat]
      exact (hs k (k+1) (k+i) le_rfl (by omega) (by omega) (by omega)).le
    · exact ⟨2, mem_range.mpr (by omega), hs k (k+1) (k+2) le_rfl (by omega) (by omega) (by omega)⟩
  have e : destination n p - p k =
      (2 * (n : ℝ) - 1)⁻¹ • ((2 : ℝ) • ∑ i ∈ range n, (p (k+i) - p k)) := by
    rw [← neg_sub (p k), error_identity (by omega) hp k,
        ← smul_neg, ← smul_neg, ← sum_neg_distrib]
    simp only [neg_sub]
  unfold area at *
  rw [e, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (by linarith)) (mul_pos (by norm_num) hpos)

/-- Even the infinite supporting line of a stroke misses the limit. -/
theorem line_misses (hn : 3 ≤ n) (hp : Follows n p) (h : Clockwise n p 0)
    (k : ℕ) (t : ℝ) : segmentPoint p k t ≠ destination n p := by
  intro he
  have hx := limit_side hn hp h k
  rw [← he, area, segmentPoint, show (1 - t) • p k + t • p (k + 1) - p k =
    t • (p (k+1) - p k) by module, map_smul, smul_eq_mul] at hx
  have hz : wedge (p (k+1) - p k) (p (k+1) - p k) = 0 := flat (p k) (p (k+1))
  rw [hz, mul_zero] at hx
  exact (lt_irrefl _) hx

theorem square_lines_miss (hp : Follows 4 p) (h0 : p 0 = ⟨-1,-1⟩)
    (h1 : p 1 = ⟨-1,1⟩) (h2 : p 2 = ⟨1,1⟩) (h3 : p 3 = ⟨1,-1⟩)
    (k : ℕ) (t : ℝ) : segmentPoint p k t ≠ destination 4 p := by
  apply line_misses (by decide) hp _ k t
  intro i j l hi hj hl ht
  have hi' : i ≤ 1 := by omega
  have hj' : j ≤ 2 := by omega
  have hl' : l ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases l <;>
    norm_num [h0, h1, h2, h3, area, wedge]

end Midpoint
end

/- The signed double areas of the viewer's initial triples factor into a product
of three positive sines. -/
noncomputable section
namespace Midpoint

private theorem sine_product (x y : ℝ) :
    Real.sin (2*x) + Real.sin (2*y) - Real.sin (2*(x+y)) =
      4 * Real.sin x * Real.sin y * Real.sin (x+y) := by
  rw [Real.sin_add_sin, show (2*x + 2*y)/2 = x+y by ring,
    show (2*x - 2*y)/2 = x-y by ring, Real.sin_two_mul, Real.cos_sub, Real.cos_add]
  ring

private def vertexAt (c x : ℝ) : ℂ :=
  ⟨-Real.sin x / c, -Real.cos x / c⟩

private theorem circle_area (c x y z : ℝ) (hc : 0 < c) :
    area (vertexAt c x) (vertexAt c y) (vertexAt c z) =
      (Real.sin (y-x) + Real.sin (z-y) - Real.sin (z-x)) / c^2 := by
  simp only [area, wedge, LinearMap.coe_mk, AddHom.coe_mk, vertexAt, Complex.sub_re,
    Complex.sub_im, Real.sin_sub]
  field_simp
  ring

private theorem gap_sine {n : ℕ} (_hn : 3 ≤ n) {i j : ℕ} (hij : i < j) (hj : j < n) :
    0 < Real.sin (((j : ℝ) - i) * (Real.pi / n)) := by
  have h₁ : (i : ℝ) < j := by exact_mod_cast hij
  have h₂ : (j : ℝ) < n := by exact_mod_cast hj
  have h₃ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hn' : (0 : ℝ) < n := by linarith
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (sub_pos.mpr h₁) (div_pos Real.pi_pos hn')
  · rw [← mul_div_assoc, div_lt_iff₀ hn', mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos

theorem display_clockwise {n : ℕ} (hn : 3 ≤ n) : Clockwise n (displayWalk hn) 0 := by
  intro i j l _ hij hjl hl
  rw [zero_add] at hl
  have hi : i < n := by omega
  have hj : j < n := by omega
  let t := Real.pi / n
  let u := ((j : ℝ) - i) * t
  let v := ((l : ℝ) - j) * t
  have h : u+v = ((l : ℝ) - i) * t := by unfold u v; ring
  rw [display_vertices hn hi, display_vertices hn hj, display_vertices hn hl]
  change 0 < area (vertexAt (Real.cos t) ((2 * (i : ℝ) + 1) * t))
    (vertexAt (Real.cos t) ((2 * (j : ℝ) + 1) * t))
    (vertexAt (Real.cos t) ((2 * (l : ℝ) + 1) * t))
  rw [circle_area _ _ _ _ (half_angle_cos hn),
    show (2 * (j : ℝ) + 1) * t - (2 * (i : ℝ) + 1) * t = 2*u by unfold u; ring,
    show (2 * (l : ℝ) + 1) * t - (2 * (j : ℝ) + 1) * t = 2*v by unfold v; ring,
    show (2 * (l : ℝ) + 1) * t - (2 * (i : ℝ) + 1) * t = 2*(u+v) by rw [h]; ring,
    sine_product, h]
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (gap_sine hn hij hj))
    (gap_sine hn hjl hl)) (gap_sine hn (lt_trans hij hjl) hl)) (pow_pos (half_angle_cos hn) 2)

theorem display_lines_miss {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (t : ℝ) :
    segmentPoint (displayWalk hn) k t ≠ destination n (displayWalk hn) :=
  line_misses hn (regular_rule hn 0 (first n) (turn n)) (display_clockwise hn) k t

end Midpoint
end

/-!
# Triangle scaling and an exact square computation

The triangle results hold with arbitrary starting points. For the square,
we use complex numbers as Cartesian pairs, starting at the lower left.
-/

noncomputable section
open Finset Filter Topology

namespace Midpoint

section Triangle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : ℕ → E}

/-- In every triangular walk, four steps give a half-turn and a scale factor
of one quarter about the limit. -/
theorem triangle_four (hp : Follows 3 p) (k : ℕ) :
    p (k + 4) - destination 3 p =
      (-(1 / 4) : ℝ) • (p k - destination 3 p) := by
  unfold destination
  rw [← invariant hp k, show k + 4 = k + 1 + 3 by omega, hp (k + 1)]
  simp only [weighted, sum_range_succ, sum_range_zero, Nat.add_zero, zero_add,
    Nat.cast_ofNat]
  module

/-- Eight steps preserve the ray from the limit and divide lengths by sixteen. -/
theorem triangle_eight (hp : Follows 3 p) (k : ℕ) :
    p (k + 8) - destination 3 p =
      (1 / 16 : ℝ) • (p k - destination 3 p) := by
  rw [show k + 8 = k + 4 + 4 by omega, triangle_four hp (k + 4), triangle_four hp k]
  module

end Triangle

/-- Unit half-side, clockwise from the bottom left. The final branch is
consulted only at index three. -/
def square : ℕ → ℂ := walk 4 (by decide) fun
  | 0 => ⟨-1, -1⟩
  | 1 => ⟨-1, 1⟩
  | 2 => ⟨1, 1⟩
  | _ => ⟨1, -1⟩

theorem square_follows : Follows 4 square := walk_follows _ _

theorem square_initial :
    square 0 = ⟨-1, -1⟩ ∧ square 1 = ⟨-1, 1⟩ ∧
    square 2 = ⟨1, 1⟩ ∧ square 3 = ⟨1, -1⟩ := by
  unfold square
  rw [walk_initial _ _ (by decide : 0 < 4), walk_initial _ _ (by decide : 1 < 4),
      walk_initial _ _ (by decide : 2 < 4), walk_initial _ _ (by decide : 3 < 4)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The first five endpoints, including two midpoints on newly drawn segments. -/
theorem square_points :
    square 4 = ⟨-1, 0⟩ ∧ square 5 = ⟨0, 1⟩ ∧ square 6 = ⟨1, 0⟩ ∧
    square 7 = ⟨0, -1 / 2⟩ ∧ square 8 = ⟨-1 / 2, 1 / 2⟩ := by
  obtain ⟨h0, h1, h2, h3⟩ := square_initial
  have h4 : square 4 = ⟨-1, 0⟩ := by
    rw [show square 4 = _ from square_follows 0, h0, h1]
    apply Complex.ext <;> norm_num [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h5 : square 5 = ⟨0, 1⟩ := by
    rw [show square 5 = _ from square_follows 1, h1, h2]
    apply Complex.ext <;> norm_num [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h6 : square 6 = ⟨1, 0⟩ := by
    rw [show square 6 = _ from square_follows 2, h2, h3]
    apply Complex.ext <;> norm_num [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h7 : square 7 = ⟨0, -1 / 2⟩ := by
    rw [show square 7 = _ from square_follows 3, h3, h4]
    apply Complex.ext <;> norm_num [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h8 : square 8 = ⟨-1 / 2, 1 / 2⟩ := by
    rw [show square 8 = _ from square_follows 4, h4, h5]
    apply Complex.ext <;> norm_num [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  exact ⟨h4, h5, h6, h7, h8⟩

theorem square_destination : destination 4 square = ⟨1 / 7, 1 / 7⟩ := by
  obtain ⟨h0, h1, h2, h3⟩ := square_initial
  apply Complex.ext <;>
    norm_num [destination, weighted, sum_range_succ, h0, h1, h2, h3,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]

theorem square_limit : Tendsto square atTop (𝓝 (⟨1 / 7, 1 / 7⟩ : ℂ)) := by
  rw [← square_destination]
  exact tendsto_destination (by decide) square_follows

/-- The sum starts with the inward segment joining the lower right vertex
to the midpoint of the left side. No outer sides are counted. -/
theorem square_squared_lengths :
    HasSum (fun k : ℕ => ‖square (3 + k) - square (3 + k + 1)‖ ^ 2) (108 / 7) := by
  obtain ⟨_, _, _, h3⟩ := square_initial
  obtain ⟨h4, h5, h6, _, _⟩ := square_points
  have h := squared_edges (by decide) square_follows 3
  have e : energy 4 square 3 = 8 := by
    norm_num [energy, sum_range_succ, h3, h4, h5, h6, Complex.sq_norm, Complex.normSq_apply]
  rw [e, square_destination] at h
  convert h using 1
  norm_num [Complex.sq_norm, Complex.normSq_apply]

/-- Multiplying both coordinates of the k-th vertex by 2^k gives integers.
This common denominator need not be the smallest one. -/
theorem square_dyadic (k : ℕ) :
    ∃ a b : ℤ, (2 : ℝ) ^ k * (square k).re = (a : ℝ) ∧
      (2 : ℝ) ^ k * (square k).im = (b : ℝ) := by
  obtain ⟨h0, h1, h2, h3⟩ := square_initial
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact ⟨-1, -1, by norm_num [h0], by norm_num [h0]⟩
    | 1 => exact ⟨-2, 2, by norm_num [h1], by norm_num [h1]⟩
    | 2 => exact ⟨4, 4, by norm_num [h2], by norm_num [h2]⟩
    | 3 => exact ⟨8, -8, by norm_num [h3], by norm_num [h3]⟩
    | k + 4 =>
      obtain ⟨a, b, ha, hb⟩ := ih k (by omega)
      obtain ⟨c, d, hc, hd⟩ := ih (k + 1) (by omega)
      refine ⟨8 * a + 4 * c, 8 * b + 4 * d, ?_, ?_⟩
      · rw [square_follows k, Complex.smul_re, smul_eq_mul, Complex.add_re]
        push_cast
        rw [← ha, ← hc]
        simp only [pow_add, pow_one]
        ring
      · rw [square_follows k, Complex.smul_im, smul_eq_mul, Complex.add_im]
        push_cast
        rw [← hb, ← hd]
        simp only [pow_add, pow_one]
        ring

private theorem pow_two_ne_seven_mul (k : ℕ) (a : ℤ) : (2 : ℤ) ^ k ≠ 7 * a := by
  induction k generalizing a with
  | zero => rw [pow_zero]; omega
  | succ k ih =>
    rw [pow_succ]
    intro h
    apply ih (a / 2)
    omega

/-- The limiting point is never a vertex at a finite step. -/
theorem square_ne_limit (k : ℕ) : square k ≠ destination 4 square := by
  intro hk
  obtain ⟨a, _, ha, _⟩ := square_dyadic k
  rw [hk, square_destination] at ha
  change (2 : ℝ) ^ k * (1 / 7) = (a : ℝ) at ha
  have hm : (2 : ℝ) ^ k = 7 * (a : ℝ) := by linarith
  apply pow_two_ne_seven_mul k a
  exact_mod_cast hm

end Midpoint
end

/-!
# A uniform geometric bound and finite path length

The constant here is an elementary upper bound. A block contains n−1
consecutive edges and the estimates hold for any initial list.
-/

noncomputable section
open Finset Filter Topology

namespace Midpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {p : ℕ → E}

/-- Weighted squared distances to the destination. -/
def residual (n : ℕ) (p : ℕ → E) (k : ℕ) : ℝ :=
  energy n (fun i => p i - destination n p) k

/-- Uniform upper bound for the fraction of energy retained after one block. -/
def blockFactor (n : ℕ) : ℝ :=
  1 - 1 / (2 * (n : ℝ) * (n - 1 : ℝ))

private theorem shifted_rule (hp : Follows n p) (a : E) :
    Follows n (fun i => p i - a) := by
  intro i
  dsimp only
  rw [hp i]
  module

theorem residual_nonneg (hn : 2 ≤ n) (p : ℕ → E) (k : ℕ) :
    0 ≤ residual n p k :=
  energy_nonneg hn _ k

/-- Replacing the reference point by a adds W times its squared distance to L. -/
theorem energy_translate (hn : 2 ≤ n) (hp : Follows n p) (k : ℕ) (a : E) :
    energy n (fun i => p i - a) k =
      residual n p k + (2 * (n : ℝ) - 1) * ‖destination n p - a‖ ^ 2 := by
  have hd (b : E) : destination n (fun i => p i - b) = destination n p - b :=
    tendsto_nhds_unique (tendsto_destination hn (shifted_rule hp b))
      ((tendsto_destination hn hp).sub tendsto_const_nhds)
  have hs (b : E) := squared_edges hn (shifted_rule hp b) k
  have h₁ := hs a
  have h₂ := hs (destination n p)
  simp only [hd, sub_sub_sub_cancel_right, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero] at h₁ h₂
  unfold residual
  linarith only [h₁.unique h₂]

theorem residual_drop (hp : Follows n p) (k : ℕ) :
    residual n p k - residual n p (k + 1) = ‖p k - p (k + 1)‖ ^ 2 / 2 := by
  simpa only [residual, sub_sub_sub_cancel_right] using
    energy_drop (shifted_rule hp (destination n p)) k

theorem residual_antitone (hp : Follows n p) : Antitone (residual n p) := by
  apply antitone_nat_of_succ_le
  intro k
  linarith [residual_drop hp k, sq_nonneg ‖p k - p (k+1)‖]

/-- The weighted energy controls the current point, even for coincident vertices. -/
theorem error_sq_le (hn : 2 ≤ n) (p : ℕ → E) (k : ℕ) :
    ‖p k - destination n p‖ ^ 2 ≤ residual n p k := by
  have h := single_le_sum (f := fun i => ‖p (k+i) - destination n p‖ ^ 2)
    (s := range n) (fun i _ => sq_nonneg _) (mem_range.mpr (show 0 < n by omega))
  simp only [Nat.add_zero] at h
  unfold residual energy
  linarith

/-- Cauchy–Schwarz for a chord, followed by telescoping of the edge energies. -/
theorem chord_sq_le (hp : Follows n p) (k i : ℕ) :
    ‖p (k+i) - p k‖ ^ 2 ≤
      (i : ℝ) * (2 * (residual n p k - residual n p (k+i))) := by
  let d (j : ℕ) := ‖p (k+j) - p (k+j+1)‖
  have ht : ‖p (k+i) - p k‖ ≤ ∑ j ∈ range i, d j := by
    rw [norm_sub_rev]
    simpa only [d, dist_eq_norm, Nat.add_zero, Nat.add_assoc] using
      dist_le_range_sum_dist (fun j => p (k+j)) i
  have hc : (∑ j ∈ range i, d j) ^ 2 ≤ (i : ℝ) * ∑ j ∈ range i, d j ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range i) (fun _ => (1 : ℝ)) d
  have hsum : (∑ j ∈ range i, d j ^ 2) = 2 * (residual n p k - residual n p (k+i)) := by
    simpa only [residual, d, sub_sub_sub_cancel_right] using
      squared_partial (shifted_rule hp (destination n p)) k i
  rw [hsum] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hc

private theorem factor_denominator (hn : 2 ≤ n) : 1 ≤ 2 * (n : ℝ) * (n - 1 : ℝ) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

theorem blockFactor_bounds (hn : 2 ≤ n) : 0 ≤ blockFactor n ∧ blockFactor n < 1 := by
  have h := factor_denominator hn
  have hd : 0 < 2 * (n : ℝ) * (n - 1 : ℝ) := lt_of_lt_of_le zero_lt_one h
  unfold blockFactor
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by simpa using h))
  · exact sub_lt_self _ (div_pos zero_lt_one hd)

/-- The energy contracts uniformly after n−1 steps. -/
theorem residual_block (hn : 2 ≤ n) (hp : Follows n p) (k : ℕ) :
    residual n p (k + (n - 1)) ≤ blockFactor n * residual n p k := by
  let Δ := residual n p k - residual n p (k + (n - 1))
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h₀ : residual n p k ≤ 2 * ∑ i ∈ range n, ‖p (k+i) - p k‖ ^ 2 := by
    have h := energy_translate hn hp k (p k)
    simp only [energy, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
    linarith only [h, mul_nonneg (show 0 ≤ 2 * (n : ℝ) - 1 by linarith)
      (sq_nonneg ‖destination n p - p k‖)]
  have h₁ : (∑ i ∈ range n, ‖p (k+i) - p k‖ ^ 2) ≤ ∑ i ∈ range n, (i : ℝ) * (2 * Δ) := by
    apply sum_le_sum
    intro i hi
    have hi' : i < n := mem_range.mp hi
    have he := residual_antitone hp (show k+i ≤ k+(n-1) by omega)
    refine (chord_sq_le hp k i).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    unfold Δ
    linarith only [he]
  have h₂ : (∑ i ∈ range n, (i : ℝ)) * 2 = (n : ℝ) * (n - 1 : ℝ) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (sum_range_id_mul_two n)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] using h
  have h₃ : residual n p k ≤ (2 * (n : ℝ) * (n - 1 : ℝ)) * Δ := by
    rw [← sum_mul] at h₁
    refine h₀.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    rw [mul_assoc 2 (n : ℝ), ← h₂]
    ring
  have hd := lt_of_lt_of_le zero_lt_one (factor_denominator hn)
  have h₄ : residual n p k / (2 * (n : ℝ) * (n - 1 : ℝ)) ≤ Δ := by
    rw [div_le_iff₀ hd, mul_comm Δ]
    exact h₃
  unfold Δ at h₄
  unfold blockFactor
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith only [h₄]

/-- A bound for every index, not just the ends of complete blocks. -/
theorem geometric_rate (hn : 2 ≤ n) (hp : Follows n p) (k : ℕ) :
    residual n p k ≤ blockFactor n ^ (k / (n - 1)) * residual n p 0 := by
  have hb (m : ℕ) : residual n p (m * (n - 1)) ≤ blockFactor n ^ m * residual n p 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, pow_succ', mul_assoc]
      exact (residual_block hn hp _).trans
        (mul_le_mul_of_nonneg_left ih (blockFactor_bounds hn).1)
  exact (residual_antitone hp (Nat.div_mul_le_self k (n - 1))).trans (hb _)

/-- An explicit endpoint error estimate after k transitions of the window. -/
theorem endpoint_error (hn : 2 ≤ n) (hp : Follows n p) (k : ℕ) :
    ‖p k - destination n p‖ ≤
      Real.sqrt (blockFactor n ^ (k / (n - 1)) * residual n p 0) :=
  Real.le_sqrt_of_sq_le ((error_sq_le hn p k).trans (geometric_rate hn hp k))

private theorem partial_blocks {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (b : ℕ) {r : ℝ} (hr : r < 1) (hb : ∀ k, f (k+b) ≤ r * f k) (m : ℕ) :
    (∑ i ∈ range m, f i) ≤ (∑ i ∈ range b, f i) / (1 - r) := by
  have ha : (∑ i ∈ range m, f i) ≤ ∑ i ∈ range (b+m), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hf i)
  rw [sum_range_add] at ha
  have hc : (∑ i ∈ range m, f (b+i)) ≤ r * ∑ i ∈ range m, f i := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => by rw [Nat.add_comm]; exact hb i)
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  linarith only [ha, hc]

/-- A uniform upper bound for finite portions of the tail, independent of its length. -/
theorem partial_length_bound (hn : 2 ≤ n) (hp : Follows n p) (m t : ℕ) :
    (∑ k ∈ range t, ‖p (m+k) - p (m+k+1)‖) ≤
      (n - 1 : ℝ) * Real.sqrt (2 * residual n p m) / (1 - Real.sqrt (blockFactor n)) := by
  let f (k : ℕ) := Real.sqrt (2 * residual n p (m+k))
  have hq := blockFactor_bounds hn
  have hr : Real.sqrt (blockFactor n) < 1 := by
    simpa using Real.sqrt_lt_sqrt hq.1 hq.2
  have hb (k : ℕ) : f (k+(n-1)) ≤ Real.sqrt (blockFactor n) * f k := by
    unfold f
    rw [← Nat.add_assoc, ← Real.sqrt_mul hq.1, mul_left_comm (blockFactor n)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (residual_block hn hp _) (by norm_num))
  have ha : (∑ k ∈ range t, ‖p (m+k) - p (m+k+1)‖) ≤ ∑ k ∈ range t, f k := by
    apply sum_le_sum
    intro k _
    apply Real.le_sqrt_of_sq_le
    linarith only [residual_drop hp (m+k), residual_nonneg hn p (m+k+1)]
  have hf (i : ℕ) : 0 ≤ f i := Real.sqrt_nonneg (2 * residual n p (m+i))
  have ht := partial_blocks (f := f) (r := Real.sqrt (blockFactor n)) hf (n-1) hr hb t
  refine le_trans (le_trans ha ht) ?_
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
  have hc : (∑ k ∈ range (n-1), f k) ≤
      ∑ _k ∈ range (n-1), Real.sqrt (2 * residual n p m) := by
    apply sum_le_sum
    intro i _
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (residual_antitone hp (Nat.le_add_right m i)) (by norm_num))
  simpa only [sum_const, card_range, nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] using hc

/-- The infinite polygonal walk is rectifiable, including any offset tail. -/
theorem finite_length (hn : 2 ≤ n) (hp : Follows n p) (m : ℕ) :
    Summable (fun k => ‖p (m+k) - p (m+k+1)‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) (partial_length_bound hn hp m)

/-- A certified upper bound for the length still to be drawn after reaching p_m. -/
theorem length_bound (hn : 2 ≤ n) (hp : Follows n p) (m : ℕ) :
    (∑' k, ‖p (m+k) - p (m+k+1)‖) ≤
      (n - 1 : ℝ) * Real.sqrt (2 * residual n p m) / (1 - Real.sqrt (blockFactor n)) :=
  Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (partial_length_bound hn hp m)

end Midpoint
end

/-!
# All later contacts with an edge

For an earlier directed edge, every later open edge lies strictly on the
clockwise side of its supporting line. Endpoints account for all contacts.
-/
noncomputable section
namespace Midpoint

variable {p : ℕ → ℂ} {n : ℕ}

private theorem area_on_segment (a b : ℂ) (p : ℕ → ℂ) (j : ℕ) (t : ℝ) :
    area a b (segmentPoint p j t) =
      (1-t) * area a b (p j) + t * area a b (p (j+1)) := by
  unfold area segmentPoint
  rw [show (1 - t) • p j + t • p (j + 1) - a =
    (1-t) • (p j - a) + t • (p (j+1) - a) by module,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem on_own_line (p : ℕ → ℂ) (i : ℕ) (s : ℝ) :
    area (p i) (p (i+1)) (segmentPoint p i s) = 0 := by
  rw [area_on_segment]
  have hf : area (p i) (p (i+1)) (p (i+1)) = 0 := by simp [area, wedge, mul_comm]
  rw [hf]
  simp [area]

private theorem midpoint_contact (hp : Follows n p) (i : ℕ) :
    p (i+n) = segmentPoint p i (1/2) := by
  rw [hp i, segmentPoint]
  module

/-- Exactly one later vertex returns to the line of an edge after its two ends. -/
theorem vertex_contact (hn : 3 ≤ n) (hp : Follows n p) (h : Clockwise n p 0)
    (i j : ℕ) (hij : i ≤ j) :
    0 ≤ area (p i) (p (i+1)) (p j) ∧
    (area (p i) (p (i+1)) (p j) = 0 ↔ j = i ∨ j = i+1 ∨ j = i+n) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h0 : j = i
    · subst j
      simp [area]
    by_cases h1 : j = i + 1
    · subst j
      have hf : area (p i) (p (i+1)) (p (i+1)) = 0 := by simp [area, wedge, mul_comm]
      simp [hf]
    by_cases he : j < i + n
    · have ha := clockwise_windows hp h i i (i+1) j le_rfl (by omega) (by omega) he
      exact ⟨ha.le, fun hz => (ha.ne' hz).elim, fun hx => by omega⟩
    obtain ⟨k, hk, hkj⟩ : ∃ k, i ≤ k ∧ j = k + n :=
      ⟨j-n, by omega, by omega⟩
    obtain ⟨ha, ea⟩ := ih k (by omega) hk
    obtain ⟨hb, eb⟩ := ih (k+1) (by omega) (by omega)
    rw [hkj, midpoint_contact hp k, area_on_segment]
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hz
      have hu := ea.mp (by linarith)
      have hv := eb.mp (by linarith)
      omega
    · intro hx
      rw [ea.mpr (by omega), eb.mpr (by omega)]
      ring

/-- The whole open edge lies strictly to the right of any earlier edge. -/
theorem interior_side (hn : 3 ≤ n) (hp : Follows n p) (h : Clockwise n p 0)
    {i j : ℕ} (hij : i < j) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < area (p i) (p (i+1)) (segmentPoint p j t) := by
  obtain ⟨ha, ea⟩ := vertex_contact hn hp h i j hij.le
  obtain ⟨hb, eb⟩ := vertex_contact hn hp h i (j+1) (by omega)
  rw [area_on_segment]
  have hr := sub_pos.mpr ht.2
  by_cases hx : area (p i) (p (i+1)) (p j) = 0
  · have hu := ea.mp hx
    have hv : 0 < area (p i) (p (i+1)) (p (j+1)) :=
      lt_of_le_of_ne hb (fun hz => by have := eb.mp hz.symm; omega)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le ha) (mul_pos ht.1 hv)
  exact add_pos_of_pos_of_nonneg (mul_pos hr (lt_of_le_of_ne ha (Ne.symm hx)))
    (mul_nonneg ht.1.le hb)

/-- A later open segment avoids even the infinite line through an older edge. -/
theorem display_no_crossings (hn : 3 ≤ n) {i j : ℕ} (hij : i < j)
    (s : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    segmentPoint (displayWalk hn) i s ≠ segmentPoint (displayWalk hn) j t := by
  intro he
  have hz := on_own_line (displayWalk hn) i s
  rw [he] at hz
  exact (interior_side hn (regular_rule hn 0 (first n) (turn n))
    (display_clockwise hn) hij ht).ne' hz

private theorem parameter_unique (hn : 3 ≤ n) (hp : Follows n p)
    (h : Clockwise n p 0) (i : ℕ) {s t : ℝ}
    (he : segmentPoint p i s = segmentPoint p i t) : s = t := by
  have hd : p (i+1) - p i ≠ 0 := by
    intro hz
    have ha := clockwise_windows hp h i i (i+1) (i+2) le_rfl (by omega) (by omega) (by omega)
    rw [area, hz] at ha
    simp [wedge] at ha
  have hz : (s-t) • (p (i+1) - p i) = 0 := by
    calc
      _ = segmentPoint p i s - segmentPoint p i t := by unfold segmentPoint; module
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hd)

/-- All contacts between distinct closed strokes, with the exact parameters.
The three possibilities are the common tip, departure from a midpoint, or
arrival at a midpoint. The earlier parameter s can range over the entire line. -/
theorem contact_iff (hn : 3 ≤ n) (hp : Follows n p) (h : Clockwise n p 0)
    {i j : ℕ} (hij : i < j) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segmentPoint p i s = segmentPoint p j t ↔
      (j = i+1 ∧ s = 1 ∧ t = 0) ∨ (j = i+n ∧ s = 1/2 ∧ t = 0) ∨
      (j+1 = i+n ∧ s = 1/2 ∧ t = 1) := by
  have z (k : ℕ) : segmentPoint p k 0 = p k := by simp [segmentPoint]
  have u (k : ℕ) : segmentPoint p k 1 = p (k+1) := by simp [segmentPoint]
  have mid := midpoint_contact hp i
  constructor
  · intro eq
    have hz := on_own_line p i s
    rw [eq] at hz
    by_cases ht0 : t = 0
    · rw [ht0, z] at hz eq
      have hj := (vertex_contact hn hp h i j hij.le).2.mp hz
      by_cases hj1 : j = i + 1
      · left
        refine ⟨hj1, parameter_unique hn hp h i ?_, ht0⟩
        rw [eq, u, hj1]
      have hjn : j = i + n := by omega
      right; left
      refine ⟨hjn, parameter_unique hn hp h i ?_, ht0⟩
      rw [eq, hjn, mid]
    by_cases ht1 : t = 1
    · rw [ht1, u] at hz eq
      have hj := (vertex_contact hn hp h i (j+1) (by omega)).2.mp hz
      have hjn : j + 1 = i + n := by omega
      right; right
      refine ⟨hjn, parameter_unique hn hp h i ?_, ht1⟩
      rw [eq, hjn, mid]
    have hin : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    exact ((interior_side hn hp h hij hin).ne' hz).elim
  · rintro (⟨hj, hs, ht'⟩ | ⟨hj, hs, ht'⟩ | ⟨hj, hs, ht'⟩)
    · rw [hs, ht', u, z, hj]
    · rw [hs, ht', z, hj, mid]
    · rw [hs, ht', u, hj, mid]

theorem display_contact_iff (hn : 3 ≤ n) {i j : ℕ} (hij : i < j) (s : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segmentPoint (displayWalk hn) i s = segmentPoint (displayWalk hn) j t ↔
      (j = i+1 ∧ s = 1 ∧ t = 0) ∨ (j = i+n ∧ s = 1/2 ∧ t = 0) ∨
      (j+1 = i+n ∧ s = 1/2 ∧ t = 1) :=
  contact_iff hn (regular_rule hn 0 (first n) (turn n)) (display_clockwise hn) hij s ht

end Midpoint
end

/-!
# Shoelace area and the triangles removed by the walk

The orientation convention is clockwise. The function `area` is a signed
double area, whereas both `windowArea` and `cutArea` use ordinary area units.
-/

noncomputable section
open Finset Filter Topology
namespace Midpoint

variable {n : ℕ} {p : ℕ → ℂ}

/-- Clockwise shoelace area of n consecutive vertices, including the closing edge. -/
def windowArea (n : ℕ) (p : ℕ → ℂ) (k : ℕ) : ℝ :=
  ((∑ i ∈ range (n-1), wedge (p (k+i)) (p (k+i+1))) +
    wedge (p (k+(n-1))) (p k)) / 2

/-- Area of the triangle bounded by the old corner, the new midpoint and the pen. -/
def cutArea (n : ℕ) (p : ℕ → ℂ) (k : ℕ) : ℝ :=
  area (p k) (p (k+n)) (p (k+(n-1))) / 2

/-- Midpoint subdivision halves the area of the full corner triangle. -/
theorem cut_area_formula (hp : Follows n p) (k : ℕ) :
    cutArea n p k = area (p k) (p (k+1)) (p (k+(n-1))) / 4 := by
  rw [cutArea, hp k]
  simp only [area, wedge, LinearMap.coe_mk, AddHom.coe_mk, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem cut_area_pos (hn : 3 ≤ n) (hp : Follows n p) (h : Clockwise n p 0) (k : ℕ) :
    0 < cutArea n p k := by
  rw [cut_area_formula hp k]
  exact div_pos (clockwise_windows hp h k k (k+1) (k+(n-1)) le_rfl
    (by omega) (by omega) (by omega)) (by norm_num)

/-- The interior edge terms in consecutive shoelace sums cancel. -/
private theorem shoelace_shift (f : ℕ → ℝ) (k m : ℕ) :
    (∑ i ∈ range m, f (k+1+i)) = (∑ i ∈ range m, f (k+i)) + f (k+m) - f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih, show k+1+m = k+(m+1) by omega]
    ring

private theorem corner_wedge (a b c : ℂ) :
    wedge a b + wedge c a - wedge c ((2 : ℝ)⁻¹ • (a+b)) -
      wedge ((2 : ℝ)⁻¹ • (a+b)) b = area a b c / 2 := by
  simp only [area, wedge, LinearMap.coe_mk, AddHom.coe_mk, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- One step loses exactly the area of the clipped triangle. -/
theorem area_drop (hn : 3 ≤ n) (hp : Follows n p) (k : ℕ) :
    windowArea n p k - windowArea n p (k+1) = cutArea n p k := by
  rw [cut_area_formula hp k]
  unfold windowArea
  rw [shoelace_shift (fun i => wedge (p i) (p (i+1))) k (n-1)]
  rw [show k+1+(n-1) = k+n by omega, show k+(n-1)+1 = k+n by omega, hp k]
  linarith only [corner_wedge (p k) (p (k+1)) (p (k+(n-1)))]

theorem area_strictAnti (hn : 3 ≤ n) (hp : Follows n p) (h : Clockwise n p 0) :
    StrictAnti (windowArea n p) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  linarith only [area_drop hn hp k, cut_area_pos hn hp h k]

/-- At every finite step the removed areas plus the remaining area equal the initial area. -/
theorem partial_areas (hn : 3 ≤ n) (hp : Follows n p) (m : ℕ) :
    (∑ k ∈ range m, cutArea n p k) = windowArea n p 0 - windowArea n p m := by
  simp_rw [← area_drop hn hp]
  exact sum_range_sub' (windowArea n p) m

private theorem wedge_vanishes {f g : ℕ → ℂ} {z : ℂ}
    (hf : Tendsto f atTop (𝓝 z)) (hg : Tendsto g atTop (𝓝 z)) :
    Tendsto (fun k => wedge (f k) (g k)) atTop (𝓝 0) := by
  have hr {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 z)) :
      Tendsto (fun k => (u k).re) atTop (𝓝 z.re) :=
    (Complex.continuous_re.tendsto z).comp hu
  have hi {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 z)) :
      Tendsto (fun k => (u k).im) atTop (𝓝 z.im) :=
    (Complex.continuous_im.tendsto z).comp hu
  rw [show (0 : ℝ) = z.im * z.re - z.re * z.im by ring]
  exact ((hi hf).mul (hr hg)).sub ((hr hf).mul (hi hg))

/-- All the vertices tend to the same point, so the remaining area tends to zero. -/
theorem area_vanishes (hn : 3 ≤ n) (hp : Follows n p) :
    Tendsto (windowArea n p) atTop (𝓝 0) := by
  have h := tendsto_destination (by omega) hp
  have hw (i j : ℕ) :
      Tendsto (fun k => wedge (p (k+i)) (p (k+j))) atTop (𝓝 0) :=
    wedge_vanishes (h.comp (tendsto_add_atTop_nat i)) (h.comp (tendsto_add_atTop_nat j))
  have hs : Tendsto (fun k => ∑ i ∈ range (n-1), wedge (p (k+i)) (p (k+i+1)))
      atTop (𝓝 0) := by
    simpa only [sum_const_zero, Nat.add_assoc] using
      tendsto_finset_sum (range (n-1)) (fun i _ => hw i (i+1))
  simpa only [windowArea, Nat.add_zero, zero_add, zero_div] using
    (hs.add (hw (n-1) 0)).div_const 2

theorem window_area_pos (hn : 3 ≤ n) (hp : Follows n p) (h : Clockwise n p 0) (k : ℕ) :
    0 < windowArea n p k := by
  have hm := area_strictAnti hn hp h
  have hk : 0 ≤ windowArea n p (k+1) :=
    le_of_tendsto (area_vanishes hn hp) (eventually_atTop.2
      ⟨k+1, fun _ hi => hm.antitone hi⟩)
  exact hk.trans_lt (hm (Nat.lt_succ_self k))

/-- For a clockwise seed, the series of positive triangular areas sums to the
shoelace area of the seed. -/
theorem total_areas (hn : 3 ≤ n) (hp : Follows n p) (h : Clockwise n p 0) :
    HasSum (cutArea n p) (windowArea n p 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (cut_area_pos hn hp h k).le) _]
  simp only [partial_areas hn hp]
  simpa only [sub_zero] using (area_vanishes hn hp).const_sub (windowArea n p 0)

theorem display_total_areas (hn : 3 ≤ n) :
    HasSum (cutArea n (displayWalk hn)) (windowArea n (displayWalk hn) 0) :=
  total_areas hn (regular_rule hn 0 (first n) (turn n)) (display_clockwise hn)

theorem three_vertex_area (p : ℕ → ℂ) (k : ℕ) :
    windowArea 3 p k = area (p k) (p (k+1)) (p (k+2)) / 2 := by
  rw [windowArea, show 3-1 = 2 by decide, sum_range_succ, sum_range_succ, sum_range_zero]
  simp only [Nat.add_zero, zero_add, area, wedge, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.sub_re, Complex.sub_im]
  ring

/-- A triangular window loses half its area at each stroke. -/
theorem triangle_area_half (hp : Follows 3 p) (k : ℕ) :
    windowArea 3 p (k+1) = windowArea 3 p k / 2 := by
  have h := area_drop (by decide : 3 ≤ 3) hp k
  rw [cut_area_formula hp k, show 3-1 = 2 by decide] at h
  linarith only [h, three_vertex_area p k]

theorem triangle_area_geometric (hp : Follows 3 p) (k : ℕ) :
    windowArea 3 p k = (1 / 2 : ℝ) ^ k * windowArea 3 p 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [triangle_area_half hp k, ih, pow_succ]
    ring

end Midpoint
end

/-!
# Information retained by the walk

The recurrence is reversible from any consecutive window, even though
it contracts. Its complex modes have explicit observables.
-/
noncomputable section
open Finset Filter Topology
namespace Midpoint

variable {n : ℕ}
section Inverse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p q : ℕ → E}

theorem recover_vertex (hp : Follows n p) (k : ℕ) :
    p k = (2 : ℝ) • p (k+n) - p (k+1) := by
  rw [hp k]
  module

/-- Any one window, no matter how late, identifies the entire walk. -/
theorem recover_walk (hn : 2 ≤ n) (hp : Follows n p) (hq : Follows n q) (m : ℕ)
    (same : ∀ i < n, p (m+i) = q (m+i)) : p = q := by
  induction m with
  | zero =>
    apply unique hn hp hq
    simpa only [zero_add] using same
  | succ m ih =>
    apply ih
    intro i hi
    cases i with
    | zero =>
      have ha : p (m+n) = q (m+n) := by
        rw [show m+n = m.succ+(n-1) by omega]
        exact same (n-1) (by omega)
      have hb : p (m+1) = q (m+1) := same 0 (by omega)
      rw [Nat.add_zero, recover_vertex hp m, recover_vertex hq m, ha, hb]
    | succ i =>
      rw [show m+i.succ = m.succ+i by omega]
      exact same i (by omega)

end Inverse

/-- A pure mode is a complex geometric progression obeying the midpoint law. -/
theorem mode_iff (z : ℂ) :
    Follows n (fun k => z^k) ↔ 2*z^n = 1+z := by
  constructor
  · intro hp
    have h := hp 0
    simp only [zero_add, pow_zero, pow_one, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_ofNat] at h
    rw [h]; ring
  · intro hz k
    simp only [pow_add, pow_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
    calc
      _ = (2 : ℂ)⁻¹ * (z^k * (2 * z^n)) := by ring
      _ = _ := by rw [hz]; ring

/-- The sole characteristic root on or outside the unit circle is 1. -/
theorem mode_contracts (hn : 2 ≤ n) {z : ℂ} (hz : 2*z^n = 1+z) (h : z ≠ 1) :
    ‖z‖ < 1 := by
  by_contra! he
  have ht := (edges_vanish hn ((mode_iff z).mpr hz)).norm
  rw [norm_zero] at ht
  have hpos : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  change ‖z^k-z^(k+1)‖ < ‖1-z‖ at hk
  rw [show z^k-z^(k+1) = z^k * (1-z) by ring, norm_mul, norm_pow] at hk
  exact (not_lt.mpr (le_mul_of_one_le_left hpos.le (one_le_pow₀ he))) hk


/-- A weighted sum of the current window that has an exact ratio z between steps. -/
def observable (z : ℂ) (n : ℕ) (p : ℕ → ℂ) (k : ℕ) : ℂ :=
  2 * (∑ i ∈ range n, z ^ (n-1-i) * p (k+i)) - p k

private theorem sum_shift (z : ℂ) (p : ℕ → ℂ) (k : ℕ) (hn : 2 ≤ n) :
    (∑ i ∈ range n, z ^ (n-1-i) * p (k+1+i)) =
      z * (∑ i ∈ range n, z ^ (n-1-i) * p (k+i)) + p (k+n) - z^n * p k := by
  obtain ⟨m,hm⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  subst n
  have he : (∑ i ∈ range m, z ^ (m-i) * p (k+1+i)) =
      z * (∑ i ∈ range m, z ^ (m-(i+1)) * p (k+(i+1))) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show m-i = m-(i+1)+1 by omega, pow_succ', mul_assoc,
      show k+1+i = k+(i+1) by omega]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_succ, sum_range_succ' (fun i => z^(m-i) * p (k+i)) m, he,
    Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, Nat.add_zero, pow_succ',
    show k+1+m = k+(m+1) by omega]
  let u := ∑ i ∈ range m, z ^ (m-(i+1)) * p (k+(i+1))
  change z * u + p (k+(m+1)) = z * (u + z^m * p k) + p (k+(m+1)) - z * z^m * p k
  rw [mul_add z u (z^m * p k), ← mul_assoc z (z^m) (p k),
    add_right_comm (z * u) (z * z^m * p k), add_sub_cancel_right]

theorem observable_step (hn : 2 ≤ n) {z : ℂ} (hz : 2*z^n = 1+z)
    {p : ℕ → ℂ} (hp : Follows n p) (k : ℕ) :
    observable z n p (k+1) = z * observable z n p k := by
  unfold observable
  rw [sum_shift z p k hn, hp k, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have h : z^n = (1+z)/2 := by rw [← hz]; ring
  rw [h]
  ring

theorem observable_power (hn : 2 ≤ n) {z : ℂ} (hz : 2*z^n = 1+z)
    {p : ℕ → ℂ} (hp : Follows n p) (k : ℕ) :
    observable z n p k = z^k * observable z n p 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [observable_step hn hz hp k, ih, pow_succ', mul_assoc]

theorem observable_one (p : ℕ → ℂ) (k : ℕ) :
    observable 1 n p k = weighted n p k := by
  simp only [observable, weighted, one_pow, one_mul, Complex.real_smul, Complex.ofReal_ofNat]

end Midpoint
end
