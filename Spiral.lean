import Midpoint

/-!
# Contact geometry for arbitrary internal division points

The ratio may change at every cut and may approach either endpoint. None
of the contact tests requires convergence of the walk. Later sections
prove separate results on length and limiting behavior.
-/

noncomputable section
open Midpoint
namespace Spiral

def Rule {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ) (a : ℕ → ℝ) (p : ℕ → E) : Prop := ∀ k, p (k+n) = (1-a k) • p k + a k • p (k+1)

def Inside (a : ℕ → ℝ) : Prop := ∀ k, 0 < a k ∧ a k < 1

variable {p : ℕ → ℂ} {n : ℕ} {a : ℕ → ℝ}

private theorem rotate_area (x y z : ℂ) : area x y z = area z x y := by
  simp [area, wedge]
  ring

private theorem area_on_segment (u v : ℂ) (p : ℕ → ℂ) (j : ℕ) (t : ℝ) :
    area u v (segmentPoint p j t) =
      (1-t) * area u v (p j) + t * area u v (p (j+1)) := by
  unfold area segmentPoint
  rw [show (1 - t) • p j + t • p (j + 1) - u =
    (1-t) • (p j - u) + t • (p (j+1) - u) by module,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem on_own_line (p : ℕ → ℂ) (i : ℕ) (s : ℝ) :
    area (p i) (p (i+1)) (segmentPoint p i s) = 0 := by
  rw [area_on_segment]
  have hf : area (p i) (p (i+1)) (p (i+1)) = 0 := by simp [area, wedge, mul_comm]
  rw [hf]
  simp [area]

private theorem cut_contact (hp : Rule n a p) (k : ℕ) :
    p (k+n) = segmentPoint p k (a k) := hp k

/-- Each sliding window stays strictly convex and ordered clockwise. -/
theorem clockwise_windows (hp : Rule n a p) (ha : Inside a) (h : Clockwise n p 0)
    (k : ℕ) : Clockwise n p k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i j l hi hj hl hlt
    by_cases hold : l < k + n
    · exact ih i j l (by omega) hj hl hold
    have he : l = k+n := by omega
    rw [he, cut_contact hp k, area_on_segment, rotate_area (p i) (p j) (p k),
        rotate_area (p i) (p j) (p (k+1))]
    have hu := ih k i j le_rfl (by omega) hj (by omega)
    have hv : 0 ≤ area (p (k+1)) (p i) (p j) := by
      by_cases hi' : i = k+1
      · rw [hi']
        simp [area, wedge]
      exact (ih (k+1) i j (by omega) (by omega) hj (by omega)).le
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (ha k).2) hu)
      (mul_nonneg (ha k).1.le hv)

/-- A local certificate uses only the first edge of a single window.
No orientation is required of the other edges. -/
def Front (n : ℕ) (p : ℕ → ℂ) (i : ℕ) : Prop := ∀ j : ℕ, i+2 ≤ j → j < i+n → 0 < area (p i) (p (i+1)) (p j)

theorem clockwise_front (hp : Rule n a p) (ha : Inside a) (h : Clockwise n p 0)
    (i : ℕ) : Front n p i := by
  intro j hj hl
  exact clockwise_windows hp ha h i i (i+1) j le_rfl (by omega) (by omega) hl

/-- Exactly one vertex after the old edge's two ends can lie on its line. -/
theorem front_vertex_contact (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    {i : ℕ} (h : Front n p i) (j : ℕ) (hij : i ≤ j) :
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
    · have hu := h j (by omega) he
      exact ⟨hu.le, fun hz => (hu.ne' hz).elim, fun hx => by omega⟩
    obtain ⟨k, hk, hkj⟩ : ∃ k, i ≤ k ∧ j = k + n :=
      ⟨j-n, by omega, by omega⟩
    obtain ⟨hu, eu⟩ := ih k (by omega) hk
    obtain ⟨hv, ev⟩ := ih (k+1) (by omega) (by omega)
    have hr := sub_pos.mpr (ha k).2
    have hs := (ha k).1
    have h₁ := mul_nonneg hr.le hu
    have h₂ := mul_nonneg hs.le hv
    rw [hkj, cut_contact hp k, area_on_segment]
    refine ⟨add_nonneg h₁ h₂, ?_⟩
    constructor
    · intro hz
      have h₃ : (1-a k) * area (p i) (p (i+1)) (p k) = 0 := by linarith
      have h₄ : a k * area (p i) (p (i+1)) (p (k+1)) = 0 := by linarith
      have h₅ := eu.mp ((mul_eq_zero.mp h₃).resolve_left hr.ne')
      have h₆ := ev.mp ((mul_eq_zero.mp h₄).resolve_left hs.ne')
      omega
    · intro hx
      rw [eu.mpr (by omega), ev.mpr (by omega)]
      ring

/-- Each later open segment lies strictly on the clockwise side. -/
theorem front_interior_side (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    {i j : ℕ} (h : Front n p i) (hij : i < j) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < area (p i) (p (i+1)) (segmentPoint p j t) := by
  obtain ⟨hu, eu⟩ := front_vertex_contact hn hp ha h j hij.le
  obtain ⟨hv, ev⟩ := front_vertex_contact hn hp ha h (j+1) (by omega)
  rw [area_on_segment]
  have hr := sub_pos.mpr ht.2
  by_cases hx : area (p i) (p (i+1)) (p j) = 0
  · have h₁ := eu.mp hx
    have h₂ : 0 < area (p i) (p (i+1)) (p (j+1)) :=
      lt_of_le_of_ne hv (fun hz => by have := ev.mp hz.symm; omega)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le hu) (mul_pos ht.1 h₂)
  exact add_pos_of_pos_of_nonneg (mul_pos hr (lt_of_le_of_ne hu (Ne.symm hx)))
    (mul_nonneg ht.1.le hv)

private theorem parameter_unique (hn : 3 ≤ n)
    {i : ℕ} (h : Front n p i) {s t : ℝ}
    (he : segmentPoint p i s = segmentPoint p i t) : s = t := by
  have hd : p (i+1) - p i ≠ 0 := by
    intro hz
    have hu := h (i+2) le_rfl (by omega)
    rw [area, hz] at hu
    simp [wedge] at hu
  have hz : (s-t) • (p (i+1) - p i) = 0 := by
    calc
      _ = segmentPoint p i s - segmentPoint p i t := by unfold segmentPoint; module
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hd)

/-- The only contacts are at a common tip or at the designated division point,
where two later strokes arrive and depart. The older line can be extended
arbitrarily in both directions. -/
theorem front_contact_iff (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    {i j : ℕ} (h : Front n p i) (hij : i < j) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segmentPoint p i s = segmentPoint p j t ↔
      (j = i+1 ∧ s = 1 ∧ t = 0) ∨ (j = i+n ∧ s = a i ∧ t = 0) ∨
      (j+1 = i+n ∧ s = a i ∧ t = 1) := by
  have z (k : ℕ) : segmentPoint p k 0 = p k := by simp [segmentPoint]
  have u (k : ℕ) : segmentPoint p k 1 = p (k+1) := by simp [segmentPoint]
  have mid := cut_contact hp i
  constructor
  · intro eq
    have hz := on_own_line p i s
    rw [eq] at hz
    by_cases ht0 : t = 0
    · rw [ht0, z] at hz eq
      have hj := (front_vertex_contact hn hp ha h j hij.le).2.mp hz
      by_cases hj1 : j = i + 1
      · left
        refine ⟨hj1, parameter_unique hn h ?_, ht0⟩
        rw [eq, u, hj1]
      have hjn : j = i + n := by omega
      right; left
      refine ⟨hjn, parameter_unique hn h ?_, ht0⟩
      rw [eq, hjn, mid]
    by_cases ht1 : t = 1
    · rw [ht1, u] at hz eq
      have hj := (front_vertex_contact hn hp ha h (j+1) (by omega)).2.mp hz
      have hjn : j + 1 = i + n := by omega
      right; right
      refine ⟨hjn, parameter_unique hn h ?_, ht1⟩
      rw [eq, hjn, mid]
    have hin : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    exact ((front_interior_side hn hp ha h hij hin).ne' hz).elim
  · rintro (⟨hj, hs, ht'⟩ | ⟨hj, hs, ht'⟩ | ⟨hj, hs, ht'⟩)
    · rw [hs, ht', u, z, hj]
    · rw [hs, ht', z, hj, mid]
    · rw [hs, ht', u, hj, mid]

/- Global versions for a strictly clockwise seed. -/
theorem vertex_contact (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (h : Clockwise n p 0) (i j : ℕ) (hij : i ≤ j) :
    0 ≤ area (p i) (p (i+1)) (p j) ∧
    (area (p i) (p (i+1)) (p j) = 0 ↔ j = i ∨ j = i+1 ∨ j = i+n) :=
  front_vertex_contact hn hp ha (clockwise_front hp ha h i) j hij

theorem interior_side (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (h : Clockwise n p 0) {i j : ℕ} (hij : i < j) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < area (p i) (p (i+1)) (segmentPoint p j t) :=
  front_interior_side hn hp ha (clockwise_front hp ha h i) hij ht

theorem contact_iff (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a) (h : Clockwise n p 0)
    {i j : ℕ} (hij : i < j) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segmentPoint p i s = segmentPoint p j t ↔
      (j = i+1 ∧ s = 1 ∧ t = 0) ∨ (j = i+n ∧ s = a i ∧ t = 0) ∨
      (j+1 = i+n ∧ s = a i ∧ t = 1) :=
  front_contact_iff hn hp ha (clockwise_front hp ha h i) hij s ht

private theorem blend_lower_bound {x y d t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : d ≤ x) (hy : d ≤ y) : d ≤ (1-t)*x + t*y := by
  calc
    d = (1-t)*d + t*d := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)

/-- The minimum signed double area over the entire tail is positive. One
of the first n vertices after the last contact already attains it. -/
theorem front_tail_minimum (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    {i : ℕ} (h : Front n p i) :
    ∃ m : ℕ, i+n+1 ≤ m ∧ m < i+n+1+n ∧
      0 < area (p i) (p (i+1)) (p m) ∧
      ∀ j : ℕ, i+n+1 ≤ j →
        area (p i) (p (i+1)) (p m) ≤ area (p i) (p (i+1)) (p j) := by
  let b := i+n+1
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image (Finset.range n)
    (fun l => area (p i) (p (i+1)) (p (b+l))) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hr' := Finset.mem_range.mp hr
  refine ⟨b+r, by omega, by omega, ?_, ?_⟩
  · obtain ⟨hu, eu⟩ := front_vertex_contact hn hp ha h (b+r) (by omega)
    exact lt_of_le_of_ne hu (fun hz => by have := eu.mp hz.symm; omega)
  · intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hwindow : j < b+n
      · have hm := hmin (j-b) (Finset.mem_range.mpr (by omega))
        rw [show b+(j-b) = j by omega] at hm
        exact hm
      obtain ⟨k, hk, hkj⟩ : ∃ k, b ≤ k ∧ j = k+n := ⟨j-n, by omega, by omega⟩
      rw [hkj, cut_contact hp k, area_on_segment]
      exact blend_lower_bound ⟨(ha k).1.le, (ha k).2.le⟩
        (ih k (by omega) (by omega)) (ih (k+1) (by omega) (by omega))

/-- The tail vertices stay a positive signed double area away from the line. -/
theorem front_tail_height (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    {i : ℕ} (h : Front n p i) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : ℕ, i+n+1 ≤ j → d ≤ area (p i) (p (i+1)) (p j) := by
  obtain ⟨m, _, _, hm, hmin⟩ := front_tail_minimum hn hp ha h
  exact ⟨area (p i) (p (i+1)) (p m), hm, hmin⟩

/-- This lower bound applies throughout every closed segment of the tail. -/
theorem front_tail_segment_height (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    {i : ℕ} (h : Front n p i) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : ℕ, i+n+1 ≤ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      d ≤ area (p i) (p (i+1)) (segmentPoint p j t) := by
  obtain ⟨d, hd, hv⟩ := front_tail_height hn hp ha h
  refine ⟨d, hd, ?_⟩
  intro j hj t ht
  rw [area_on_segment]
  exact blend_lower_bound ht (hv j hj) (hv (j+1) (by omega))

/-- Normalized by the length of the reference edge, the lower bound holds
in distance units even if cuts approach the endpoints. -/
theorem front_tail_signed_distance (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    {i : ℕ} (h : Front n p i) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : ℕ, i+n+1 ≤ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      d ≤ area (p i) (p (i+1)) (segmentPoint p j t) / ‖p (i+1) - p i‖ := by
  have hlen : 0 < ‖p (i+1) - p i‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hu := h (i+2) le_rfl (by omega)
    rw [area, hz] at hu
    simp [wedge] at hu
  obtain ⟨d, hd, hv⟩ := front_tail_segment_height hn hp ha h
  exact ⟨d / ‖p (i+1) - p i‖, div_pos hd hlen,
    fun j hj t ht => div_le_div_of_nonneg_right (hv j hj t ht) hlen.le⟩

theorem tail_minimum (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (h : Clockwise n p 0) (i : ℕ) :
    ∃ m : ℕ, i+n+1 ≤ m ∧ m < i+n+1+n ∧
      0 < area (p i) (p (i+1)) (p m) ∧
      ∀ j : ℕ, i+n+1 ≤ j →
        area (p i) (p (i+1)) (p m) ≤ area (p i) (p (i+1)) (p j) :=
  front_tail_minimum hn hp ha (clockwise_front hp ha h i)

theorem tail_height (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (h : Clockwise n p 0) (i : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : ℕ, i+n+1 ≤ j → d ≤ area (p i) (p (i+1)) (p j) :=
  front_tail_height hn hp ha (clockwise_front hp ha h i)

theorem tail_segment_height (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (h : Clockwise n p 0) (i : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : ℕ, i+n+1 ≤ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      d ≤ area (p i) (p (i+1)) (segmentPoint p j t) :=
  front_tail_segment_height hn hp ha (clockwise_front hp ha h i)

theorem tail_signed_distance (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (h : Clockwise n p 0) (i : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : ℕ, i+n+1 ≤ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      d ≤ area (p i) (p (i+1)) (segmentPoint p j t) / ‖p (i+1) - p i‖ :=
  front_tail_signed_distance hn hp ha (clockwise_front hp ha h i)

section Projection

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {q : ℕ → E}

/-- Real affine maps commute with every update. -/
theorem affine_rule (hp : Rule n a q) (f : E →ᵃ[ℝ] ℂ) : Rule n a (f ∘ q) := by
  intro k
  simp only [Function.comp_apply, hp k]
  simpa only [AffineMap.lineMap_apply_module] using f.apply_lineMap (q k) (q (k+1)) (a k)

/-- A single supporting edge in an affine projection suffices. The map need
not be injective, and the ambient vector space need not carry a norm. -/
theorem affine_front_contact_iff (hn : 3 ≤ n) (hp : Rule n a q) (ha : Inside a)
    (f : E →ᵃ[ℝ] ℂ) {i j : ℕ} (h : Front n (f ∘ q) i)
    (hij : i < j) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1-s) • q i + s • q (i+1) = (1-t) • q j + t • q (j+1) ↔
      (j = i+1 ∧ s = 1 ∧ t = 0) ∨ (j = i+n ∧ s = a i ∧ t = 0) ∨
      (j+1 = i+n ∧ s = a i ∧ t = 1) := by
  constructor
  · intro eq
    apply (front_contact_iff hn (affine_rule hp f) ha h hij s ht).mp
    have image (k : ℕ) (u : ℝ) :
        f ((1-u) • q k + u • q (k+1)) = segmentPoint (f ∘ q) k u := by
      simpa only [AffineMap.lineMap_apply_module, segmentPoint, Function.comp_apply] using
        f.apply_lineMap (q k) (q (k+1)) u
    rw [← image, ← image, eq]
  · rintro (⟨hj, hs, ht'⟩ | ⟨hj, hs, ht'⟩ | ⟨hj, hs, ht'⟩)
    · simp [hj, hs, ht']
    · simp [hj, hs, ht', hp i]
    · simp [hj, hs, ht', hp i]

/-- Strict clockwise order of the projected seed certifies every pair of
strokes, even in an infinite-dimensional real vector space. -/
theorem affine_contact_iff (hn : 3 ≤ n) (hp : Rule n a q) (ha : Inside a)
    (f : E →ᵃ[ℝ] ℂ) (h : Clockwise n (f ∘ q) 0)
    {i j : ℕ} (hij : i < j) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1-s) • q i + s • q (i+1) = (1-t) • q j + t • q (j+1) ↔
      (j = i+1 ∧ s = 1 ∧ t = 0) ∨ (j = i+n ∧ s = a i ∧ t = 0) ∨
      (j+1 = i+n ∧ s = a i ∧ t = 1) :=
  affine_front_contact_iff hn hp ha f (clockwise_front (affine_rule hp f) ha h i) hij s ht

end Projection
end Spiral
end

/-!
# A sharp threshold for initially flat or repeated vertices

No compactness or lower bound on the division fractions is needed.
-/
noncomputable section
open Midpoint
namespace Spiral

def Weak (n : ℕ) (p : ℕ → ℂ) (b : ℕ) : Prop :=
  ∀ i j k : ℕ, b ≤ i → i < j → j < k → k < b+n → 0 ≤ area (p i) (p j) (p k)

def Rich (p : ℕ → ℂ) (b w : ℕ) : Prop :=
  ∃ i j k, b ≤ i ∧ i < j ∧ j < k ∧ k < b+w ∧ 0 < area (p i) (p j) (p k)

variable {p : ℕ → ℂ} {n : ℕ} {a : ℕ → ℝ}

private theorem split_area (hp : Rule n a p) (e j k : ℕ) :
    area (p j) (p k) (p (e+n)) = (1-a e)*area (p e) (p j) (p k) +
      a e*area (p (e+1)) (p j) (p k) := by
  rw [hp e]
  simp [area, wedge]
  ring

theorem weak_windows (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0) (b : ℕ) :
    Weak n p b := by
  induction b with
  | zero => exact hw
  | succ b ih =>
    intro i j k hi hij hjk hk
    by_cases h : k < b+n
    · exact ih i j k (by omega) hij hjk h
    rw [show k = b+n by omega, split_area hp]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr (ha b).2.le)
      (ih b i j le_rfl (by omega) hij (by omega))) (mul_nonneg (ha b).1.le ?_)
    by_cases hx : i = b+1
    · rw [hx]; simp [area, wedge]
    exact ih (b+1) i j (by omega) (by omega) hij (by omega)

/-- Transfer one positive triple to an endpoint with either of its parents. -/
private theorem push_triple (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    {i j k e : ℕ} (h : 0 < area (p i) (p j) (p k)) (hi : e ≤ i) (hi' : i ≤ e+1)
    (hj : e < j) (hk : j < k) (he : k < e+n) : 0 < area (p j) (p k) (p (e+n)) := by
  have h₁ := weak_windows hp ha hw e e j k le_rfl hj hk he
  have h₂ : 0 ≤ area (p (e+1)) (p j) (p k) := by
    by_cases hj' : j = e+1
    · rw [hj']; simp [area, wedge]
    exact weak_windows hp ha hw e (e+1) j k (by omega) (by omega) hk he
  rw [split_area hp]
  have he' := sub_pos.mpr (ha e).2
  rcases show i = e ∨ i = e+1 by omega with rfl | h'
  · exact add_pos_of_pos_of_nonneg (mul_pos he' h) (mul_nonneg (ha _).1.le h₂)
  · rw [h'] at h
    exact add_pos_of_nonneg_of_pos (mul_nonneg he'.le h₁) (mul_pos (ha e).1 h)

theorem rich_windows (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hr : Rich p 0 n) (b : ℕ) : Rich p b n := by
  induction b with
  | zero => exact hr
  | succ b ih =>
    obtain ⟨i,j,k,hi,hj,hk,he,h⟩ := ih
    by_cases hb : i = b
    · exact ⟨j,k,b+n,by omega,hk,he,by omega,
        push_triple hp ha hw h hi (by omega) (by omega) hk he⟩
    exact ⟨i,j,k,by omega,hj,hk,by omega,h⟩

private theorem quadrangle (u v w z : ℂ) :
    area u v w = area u v z + area v w z - area u w z := by
  simp [area, wedge]
  ring

/-- After just three updates the last n−1 vertices contain a positive triple. -/
theorem rich_first (hn : 4 ≤ n) (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hr : Rich p 0 n) (b : ℕ) : Rich p (b+3) (n-1) := by
  have ht : ∃ i j k, b ≤ i ∧ i < j ∧ j < k ∧ b+3 ≤ k ∧ k < b+n ∧
      0 < area (p i) (p j) (p k) := by
    obtain ⟨i,j,k,hi,hj,hk,he,h⟩ := rich_windows hp ha hw hr b
    by_cases h3 : b+3 ≤ k
    · exact ⟨i,j,k,hi,hj,hk,h3,he,h⟩
    rw [quadrangle (p i) (p j) (p k) (p (b+3))] at h
    have hx := weak_windows hp ha hw b i k (b+3) hi (by omega) (by omega) (by omega)
    by_cases hy : 0 < area (p i) (p j) (p (b+3))
    · exact ⟨i,j,b+3,hi,hj,by omega,le_rfl,by omega,hy⟩
    exact ⟨j,k,b+3,by omega,hk,by omega,le_rfl,by omega,by linarith⟩
  obtain ⟨i,j,k,hi,hj,hk,h3,he,h⟩ := ht
  by_cases h₂ : j < b+3
  · have h' := push_triple hp ha hw h hi (by omega) (by omega) hk he
    exact ⟨k,b+n,b+1+n,h3,he,by omega,by omega,
      push_triple hp ha hw h' (by omega) (by omega) (by omega) he (by omega)⟩
  by_cases h₁ : i < b+3
  · let e := min i (b+1)
    exact ⟨j,k,e+n,by omega,hk,by omega,by omega,
      push_triple hp ha hw h (by omega) (by omega) (by omega) hk (by omega)⟩
  exact ⟨i,j,k,by omega,hj,hk,by omega,h⟩

/-- Internal divisions take a rich block of length w+1 to one of length w. -/
theorem rich_shorter (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    {b w : ℕ} (hw₀ : 3 ≤ w) (hw₁ : w < n) (hr : Rich p b (w+1)) : Rich p (b+n) w := by
  obtain ⟨i,j,k,hi,hj,hk,he,h⟩ := hr
  let x := min i (b+w-3)
  let y := min j (b+w-2)
  let z := min k (b+w-1)
  have hxy : x < y := by omega
  have hyz : y < z := by omega
  have h₁ : 0 < area (p j) (p k) (p (x+n)) :=
    push_triple hp ha hw h (by omega) (by omega) (by omega) hk (by omega)
  have h₂ : 0 < area (p k) (p (x+n)) (p (y+n)) :=
    push_triple hp ha hw h₁ (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨x+n,y+n,z+n,by omega,by omega,by omega,by omega,
    push_triple hp ha hw h₂ (by omega) (by omega) (by omega) (by omega) (by omega)⟩

theorem rich_sweeps (hn : 4 ≤ n) (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hr : Rich p 0 n) (b m : ℕ) (hm : m ≤ n-4) : Rich p (b+3+m*n) (n-1-m) := by
  induction m with
  | zero => simpa using rich_first hn hp ha hw hr b
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    apply rich_shorter hp ha hw (by omega) (by omega)
    rw [show n-1-(m+1)+1 = n-1-m by omega]
    exact ih (by omega)

theorem late_turn (hn : 4 ≤ n) (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hr : Rich p 0 n) {b : ℕ} (hb : 3+(n-4)*n ≤ b) :
    0 < area (p b) (p (b+1)) (p (b+2)) := by
  have h := rich_sweeps hn hp ha hw hr (b-(3+(n-4)*n)) (n-4) le_rfl
  rw [show b-(3+(n-4)*n)+3+(n-4)*n = b by omega, show n-1-(n-4) = 3 by omega] at h
  obtain ⟨i,j,k,hi,hj,hk,he,h⟩ := h
  rwa [show i = b by omega, show j = b+1 by omega, show k = b+2 by omega] at h

theorem between_heights (A B D C F : ℂ) (hd : 0 < area A B D) (hf : 0 < area A B F)
    (hc : 0 ≤ area A B C) (hl : 0 ≤ area A D C) (hr : 0 ≤ area B C F) :
    0 < area A B C := by
  have eq : area A D C * area A B F + area B C F * area A B D +
      area A B D * area A B F = area A B C * (area A D F + area A B D) := by
    simp [area, wedge]
    ring
  rcases eq_or_lt_of_le hc with h | h
  · rw [← h, zero_mul] at eq
    exact False.elim ((add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg hl hf.le) (mul_nonneg hr hd.le)) (mul_pos hd hf)).ne' eq)
  exact h

theorem threshold_formula (hn : 4 ≤ n) : (n-2)^2 = 4+(n-4)*n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4+m-2 = m+2 by omega, show 4+m-4 = m by omega]
  ring

theorem front_test (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (i : ℕ) : Front n p i ↔
      0 < area (p i) (p (i+1)) (p (i+2)) ∧
      0 < area (p i) (p (i+1)) (p (i+n-1)) := by
  constructor
  · intro h
    exact ⟨h _ le_rfl (by omega), h _ (by omega) (by omega)⟩
  rintro ⟨hd,hf⟩ j hj hj'
  by_cases hu : j = i+2
  · rwa [hu]
  by_cases hv : j = i+n-1
  · rwa [hv]
  have ht := weak_windows hp ha hw i
  exact between_heights _ _ _ _ _ hd hf
    (ht i (i+1) j le_rfl (by omega) (by omega) hj')
    (ht i (i+2) j le_rfl (by omega) (by omega) hj')
    (ht (i+1) j (i+n-1) (by omega) (by omega) (by omega) (by omega))

theorem late_front (hn : 4 ≤ n) (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hr : Rich p 0 n) {i : ℕ} (hi : (n-2)^2 ≤ i) : Front n p i := by
  rw [threshold_formula hn] at hi
  have hd := late_turn hn hp ha hw hr (b := i) (by omega)
  have h₀ := late_turn hn hp ha hw hr (b := i-1) (by omega)
  rw [show i-1+1=i by omega, show i-1+2=i+1 by omega] at h₀
  have hf : 0 < area (p i) (p (i+1)) (p (i-1+n)) :=
    push_triple hp ha hw h₀ le_rfl (by omega) (by omega) (by omega) (by omega)
  apply (front_test (by omega) hp ha hw i).mpr
  exact ⟨hd, by rwa [show i+n-1 = i-1+n by omega]⟩

/-- The repeated entry in a sharp example survives one fewer place per sweep. -/
theorem repeat_sweeps (hp : Rule n a p) {c : ℂ}
    (hr : ∀ i, 2 ≤ i → i < n → p i = c) (m j : ℕ) (hj : 2 ≤ j) (hj' : j + m < n) :
    p (j+m*n) = c := by
  induction m generalizing j with
  | zero => simpa using hr j hj (by omega)
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hp (j+m*n),
      show j + m*n + 1 = j+1 + m*n by omega,
      ih j hj (by omega), ih (j+1) (by omega) (by omega)]
    module

def extremal (i : ℕ) : ℂ := if i = 0 then 0 else if i = 1 then Complex.I else 1

theorem extremal_seed (hn : 4 ≤ n) (hs : ∀ i, i < n → p i = extremal i) :
    Weak n p 0 ∧ Rich p 0 n := by
  constructor
  · intro i j k _ hij hjk hk
    rw [hs i (by omega), hs j (by omega), hs k (by omega)]
    simp only [extremal, if_neg (show j ≠ 0 by omega), if_neg (show k ≠ 0 by omega),
      if_neg (show k ≠ 1 by omega)]
    by_cases h : j = 1
    · rw [h, show i = 0 by omega]
      norm_num [area, wedge]
    simp [h, area, wedge, mul_comm]
  · refine ⟨0,1,2,by omega,by omega,by omega,by omega,?_⟩
    rw [hs 0 (by omega), hs 1 (by omega), hs 2 (by omega)]
    norm_num [extremal, area, wedge]

/-- Edge i, exactly one position before the bound, has a later contact
at parameter zero. This is excluded by all three legal contact types. -/
theorem premature_contact (hn : 4 ≤ n) (hp : Rule n a p)
    (hs : ∀ i, i < n → p i = extremal i) :
    ∃ i j, i+1 = (n-2)^2 ∧ j = i+n-2 ∧ i < j ∧
      segmentPoint p i 0 = segmentPoint p j 1 := by
  have hr : ∀ i, 2 ≤ i → i < n → p i = 1 := by
    intro i hi hi'
    rw [hs i hi']
    simp [extremal, show i ≠ 0 by omega, show i ≠ 1 by omega]
  let i := 3+(n-4)*n
  have h₁ : p (i-1) = 1 := by
    rw [show i-1 = 2+(n-4)*n by omega]
    exact repeat_sweeps hp hr (n-4) 2 (by omega) (by omega)
  have h₂ : p i = 1 := repeat_sweeps hp hr (n-4) 3 (by omega) (by omega)
  refine ⟨i,i+n-2,by rw [threshold_formula hn]; omega,rfl,by omega,?_⟩
  simp only [segmentPoint, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
  rw [show i+n-2+1 = i-1+n by omega, hp (i-1), show i-1+1=i by omega, h₁, h₂]
  module

end Spiral
end

/-! # Necessary and sufficient local test for an arbitrary planar sequence -/
noncomputable section
open Midpoint
namespace Spiral

def Law (n : ℕ) (a : ℕ → ℝ) (p : ℕ → ℂ) (i : ℕ) : Prop :=
  ∀ j : ℕ, i < j → ∀ s t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
    (segmentPoint p i s = segmentPoint p j t ↔
      (j = i+1 ∧ s = 1 ∧ t = 0) ∨ (j = i+n ∧ s = a i ∧ t = 0) ∨
      (j+1 = i+n ∧ s = a i ∧ t = 1))

variable {p : ℕ → ℂ} {n i : ℕ} {a : ℕ → ℝ}

theorem law_distinct (hn : 3 ≤ n) (h : Law n a p i) : p i ≠ p (i+1) := by
  intro he
  have e : segmentPoint p i 0 = segmentPoint p (i+1) 0 := by simp [segmentPoint, he]
  have hx := (h (i+1) (by omega) 0 0 ⟨le_rfl,zero_le_one⟩).mp e
  rcases hx with h₁ | h₁ | h₁
  · exact zero_ne_one h₁.2.1
  · omega
  · exact zero_ne_one h₁.2.2

private theorem flat_param {x : ℂ} (hd : p i ≠ p (i+1))
    (he : area (p i) (p (i+1)) x = 0) : ∃ s, segmentPoint p i s = x := by
  simp [area, wedge] at he
  by_cases hx : (p (i+1)).re - (p i).re = 0
  · have hy : (p (i+1)).im - (p i).im ≠ 0 :=
      fun hy => hd (Complex.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
    rw [hx, zero_mul, sub_zero] at he
    have hc := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hy)
    refine ⟨(x.im - (p i).im) / ((p (i+1)).im - (p i).im), ?_⟩
    apply Complex.ext <;> simp only [segmentPoint, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,smul_eq_mul, sub_eq_zero.mp hx, hc] <;> field_simp <;> ring
  refine ⟨(x.re - (p i).re) / ((p (i+1)).re - (p i).re), ?_⟩
  apply Complex.ext <;> simp only [segmentPoint, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,smul_eq_mul] <;> field_simp <;> linarith

theorem first_run (hn : 3 ≤ n) (h : Law n a p i)
    {j : ℕ} (hj : i+2 ≤ j) (hj' : j < i+n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hl : j+1 < i+n ∨ t = 0) :
    area (p i) (p (i+1)) (segmentPoint p j t) ≠ 0 := by
  intro he
  obtain ⟨s,hs⟩ := flat_param (law_distinct hn h) he
  rcases (h j (by omega) s t ht).mp hs with hu | hu | hu
  · omega
  · omega
  · rcases hl with hu' | hu'
    · omega
    exact zero_ne_one (hu'.symm.trans hu.2.2)

private theorem same_sign {x y : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1-t)*x + t*y ≠ 0) :
    (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := by
  have hx : x ≠ 0 := by simpa using h 0 ⟨le_rfl, zero_le_one⟩
  have hy : y ≠ 0 := by simpa using h 1 ⟨zero_le_one, le_rfl⟩
  have cross : x-y ≠ 0 → x / (x-y) ∉ Set.Icc (0 : ℝ) 1 := by
    intro he ht
    exact h _ ht (by field_simp; ring)
  rcases lt_or_gt_of_ne hx with hn | hp <;> rcases lt_or_gt_of_ne hy with hn' | hp'
  · exact Or.inr ⟨hn, hn'⟩
  · exact (cross (by linarith) ⟨div_nonneg_of_nonpos hn.le (by linarith),
      (div_le_iff_of_neg (by linarith : x-y < 0)).mpr (by linarith)⟩).elim
  · exact (cross (by linarith) ⟨div_nonneg hp.le (by linarith),
      (div_le_iff₀ (by linarith : 0 < x-y)).mpr (by linarith)⟩).elim
  exact Or.inl ⟨hp,hp'⟩

def mirror (z : ℂ) : ℂ := ⟨z.re,-z.im⟩

theorem mirror_rule (hp : Rule n a p) : Rule n a (mirror ∘ p) := by
  intro k
  simp only [Function.comp_apply, hp k]
  apply Complex.ext <;> simp [mirror]
  ring

theorem mirror_law : Law n a (mirror ∘ p) i ↔ Law n a p i := by
  have inj : Function.Injective mirror := by
    intro x y he
    have hy := congrArg mirror he
    simpa [mirror] using hy
  have hm (j : ℕ) (s : ℝ) : segmentPoint (mirror ∘ p) j s = mirror (segmentPoint p j s) := by
    apply Complex.ext <;> simp [segmentPoint, mirror]
    ring
  simp only [Law, hm, inj.eq_iff]

theorem law_side (hn : 3 ≤ n) (h : Law n a p i) :
    Front n p i ∨ Front n (mirror ∘ p) i := by
  let H := fun j => area (p i) (p (i+1)) (p j)
  have hx : H (i+2) ≠ 0 := by
    simpa [H, segmentPoint] using first_run hn h (j := i+2) le_rfl (by omega)
      (t := 0) ⟨le_rfl, zero_le_one⟩ (Or.inr rfl)
  have aux : ∀ j, i+2 ≤ j → j < i+n →
      (0 < H (i+2) ∧ 0 < H j) ∨ (H (i+2) < 0 ∧ H j < 0) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      rcases lt_or_gt_of_ne hx with h'|h'
      · exact Or.inr ⟨h',h'⟩
      exact Or.inl ⟨h',h'⟩
    | succ j hj ih =>
      intro hl
      have pair : (0 < H j ∧ 0 < H (j+1)) ∨ (H j < 0 ∧ H (j+1) < 0) := by
        apply same_sign
        intro t ht
        have hh := first_run hn h hj (by omega) ht (Or.inl hl)
        have he : area (p i) (p (i+1)) (segmentPoint p j t) =
            (1-t)*H j + t*H (j+1) := by
          simp [segmentPoint, H, area, wedge]
          ring
        rwa [he] at hh
      rcases (ih (by omega)) with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;>
        rcases pair with ⟨h₂,h₃⟩ | ⟨h₂,h₃⟩
      · exact Or.inl ⟨h₀,h₃⟩
      · exact (lt_asymm h₁ h₂).elim
      · exact (lt_asymm h₁ h₂).elim
      exact Or.inr ⟨h₀,h₃⟩
  rcases lt_or_gt_of_ne hx with h'|h'
  · right
    intro j hj hl
    have he : area ((mirror ∘ p) i) ((mirror ∘ p) (i+1)) ((mirror ∘ p) j) = -H j := by
      simp [area, wedge, mirror, H]
      ring
    rw [he]
    exact neg_pos.mpr ((aux j hj hl).resolve_left (fun hh => lt_asymm h' hh.1)).2
  left
  intro j hj hl
  exact ((aux j hj hl).resolve_right (fun hh => lt_asymm h' hh.1)).2

end Spiral
end

/-!
# Propagation of strict and flat triples

For weakly clockwise windows the new signed area is positive precisely when
at least one of the two parent areas is positive. Thus an initial pattern of
strict and flat triples determines every later such pattern.
-/
noncomputable section
open Midpoint
namespace Spiral

def SamePattern (n : ℕ) (p q : ℕ → ℂ) (b : ℕ) : Prop :=
  ∀ i j k : ℕ, b ≤ i → i < j → j < k → k < b+n →
    (0 < area (p i) (p j) (p k) ↔ 0 < area (q i) (q j) (q k))

variable {p q : ℕ → ℂ} {n : ℕ} {a c : ℕ → ℝ}

/-- The strictness of a newly formed triple is the disjunction of the
strictness of its parents. The second parent may have a repeated index. -/
theorem split_positive_iff (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    {b i j : ℕ} (hi : b < i) (hij : i < j) (hj : j < b+n) :
    0 < area (p i) (p j) (p (b+n)) ↔
      0 < area (p b) (p i) (p j) ∨ 0 < area (p (b+1)) (p i) (p j) := by
  have hu := weak_windows hp ha hw b b i j le_rfl hi hij hj
  have hv : 0 ≤ area (p (b+1)) (p i) (p j) := by
    by_cases he : i = b+1
    · rw [he]; simp [area, wedge]
    exact weak_windows hp ha hw b (b+1) i j (by omega) (by omega) hij hj
  have hr := sub_pos.mpr (ha b).2
  have hs := (ha b).1
  rw [split_area hp]
  constructor
  · intro hx
    by_cases h₁ : 0 < area (p b) (p i) (p j)
    · exact Or.inl h₁
    right
    rw [le_antisymm (le_of_not_gt h₁) hu, mul_zero, zero_add] at hx
    exact pos_of_mul_pos_right hx hs.le
  · rintro (h₁ | h₂)
    · exact add_pos_of_pos_of_nonneg (mul_pos hr h₁) (mul_nonneg hs.le hv)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le hu) (mul_pos hs h₂)

/-- Two possibly different seeds and division schedules with matching
initial strict triples continue to match in every sliding window. -/
theorem pattern_windows (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hq : Rule n c q) (hc : Inside c) (hv : Weak n q 0)
    (same : SamePattern n p q 0) (b : ℕ) : SamePattern n p q b := by
  induction b with
  | zero => exact same
  | succ b ih =>
    intro i j k hi hij hjk hk
    by_cases hold : k < b+n
    · exact ih i j k (by omega) hij hjk hold
    have he : k = b+n := by omega
    have hi' : b < i := by omega
    have hj' : j < b+n := by omega
    rw [he, split_positive_iff hp ha hw hi' hij hj', split_positive_iff hq hc hv hi' hij hj']
    refine or_congr (ih b i j le_rfl hi' hij hj') ?_
    by_cases hx : i = b+1
    · rw [hx]; simp [area, wedge]
    exact ih (b+1) i j (by omega) (by omega) hij hj'

/-- In particular each individual edge gains strict support at exactly
the same indices in the two walks. -/
theorem pattern_front (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hq : Rule n c q) (hc : Inside c) (hv : Weak n q 0)
    (same : SamePattern n p q 0) (i : ℕ) : Front n p i ↔ Front n q i := by
  have h := pattern_windows hp ha hw hq hc hv same i
  constructor
  · intro hf j hj hk
    exact (h i (i+1) j le_rfl (by omega) (by omega) hk).mp (hf j hj hk)
  · intro hf j hj hk
    exact (h i (i+1) j le_rfl (by omega) (by omega) hk).mpr (hf j hj hk)

end Spiral
end

/-!
# Finite total movement fractions obstruct convergence

This module uses the convention that a tie point at step k is the fraction
a(k) of the way from p(k) to p(k+1). All the coefficients lie strictly
between 0 and 1. Neither a Euclidean metric nor strict convexity is needed
for the obstruction.
-/

noncomputable section
open Finset Filter Topology
namespace Spiral

variable {n : ℕ} {a : ℕ → ℝ}

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : ℕ → E}

/-- The first n entries of v prescribe all the data. -/
def walk (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℝ) (v : ℕ → E) (j : ℕ) : E :=
  if _h : j < n then v j
  else (1 - a (j-n)) • walk n hn a v (j-n) + a (j-n) • walk n hn a v (j-n+1)
termination_by j
decreasing_by all_goals omega

theorem walk_initial (hn : 2 ≤ n) (a : ℕ → ℝ) (v : ℕ → E) {i : ℕ} (hi : i < n) :
    walk n hn a v i = v i := by
  rw [walk, dif_pos hi]

theorem walk_rule (hn : 2 ≤ n) (a : ℕ → ℝ) (v : ℕ → E) : Rule n a (walk n hn a v) := by
  intro k
  rw [walk, dif_neg (by omega), Nat.add_sub_cancel]

theorem unique (hn : 2 ≤ n) (hp : Rule n a p) {q : ℕ → E} (hq : Rule n a q)
    (same : ∀ i < n, p i = q i) : p = q := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < n
    · exact same i hi
    · have he : i = i - n + n := by omega
      calc
        p i = p (i-n+n) := congrArg p he
        _ = q (i-n+n) := by
          rw [hp (i-n), hq (i-n), ih (i-n) (by omega), ih (i-n+1) (by omega)]
        _ = q i := congrArg q he.symm

theorem exists_unique (hn : 2 ≤ n) (a : ℕ → ℝ) (v : ℕ → E) :
    ∃! p : ℕ → E, Rule n a p ∧ ∀ i < n, p i = v i := by
  refine ⟨walk n hn a v, ⟨walk_rule hn a v, fun _ h => walk_initial hn a v h⟩, ?_⟩
  intro q hq
  exact unique hn hq.1 (walk_rule hn a v)
    (fun i hi => (hq.2 i hi).trans (walk_initial hn a v hi).symm)

theorem constant_rule (n : ℕ) (a : ℕ → ℝ) (x : E) :
    Rule n a (fun _ => x) := by
  intro k
  dsimp only
  rw [← add_smul, sub_add_cancel, one_smul]

end Algebra

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ → E}

/-- Sum of the distances of the current window to a proposed destination. -/
def spread (n : ℕ) (p : ℕ → E) (z : E) (k : ℕ) : ℝ :=
  ∑ i ∈ range n, dist (p (k+i)) z

omit [NormedSpace ℝ E] in
theorem spread_nonneg (n : ℕ) (p : ℕ → E) (z : E) (k : ℕ) : 0 ≤ spread n p z k :=
  sum_nonneg (fun _ _ => dist_nonneg)

theorem update_distance (hp : Rule n a p) (ha : Inside a) (k : ℕ) :
    dist (p k) (p (k+n)) = a k * dist (p k) (p (k+1)) := by
  rw [dist_eq_norm, hp k, show p k - ((1-a k) • p k + a k • p (k+1)) =
      a k • (p k - p (k+1)) by module, norm_smul, Real.norm_of_nonneg (ha k).1.le,
      dist_eq_norm]

private theorem spread_shift (f : ℕ → ℝ) (k m : ℕ) :
    (∑ i ∈ range m, f (k+1+i)) = (∑ i ∈ range m, f (k+i)) + f (k+m) - f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih, show k+1+m = k+(m+1) by omega]
    ring

/-- A single update cannot remove a larger proportion of the spread
than the corresponding coefficient. -/
theorem spread_step (hn : 2 ≤ n) (hp : Rule n a p) (ha : Inside a) (z : E) (k : ℕ) :
    (1-a k) * spread n p z k ≤ spread n p z (k+1) := by
  have hpair : dist (p k) z + dist (p (k+1)) z ≤ spread n p z k := by
    have h : (∑ i ∈ range 2, dist (p (k+i)) z) ≤ ∑ i ∈ range n, dist (p (k+i)) z :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => dist_nonneg)
    simpa only [spread, sum_range_succ, sum_range_zero, zero_add, Nat.add_zero] using h
  have hd : dist (p k) (p (k+1)) ≤ spread n p z k :=
    (dist_triangle_right (p k) (p (k+1)) z).trans hpair
  have ht := dist_triangle (p k) (p (k+n)) z
  rw [update_distance hp ha k] at ht
  unfold spread at hd ⊢
  rw [spread_shift (fun i => dist (p i) z) k n]
  linarith only [ht, mul_le_mul_of_nonneg_left hd (ha k).1.le]

/-- Finite tail estimate, valid even before imposing summability. -/
private theorem lower_from_step {f : ℕ → ℝ} (ha : Inside a)
    (hf : ∀ k, (1-a k) * f k ≤ f (k+1)) (m j : ℕ) (hj : m ≤ j) (hm : 0 ≤ f m) :
    (1 - ((∑ i ∈ range j, a i) - (∑ i ∈ range m, a i))) * f m ≤
      f j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hs : (∑ i ∈ range m, a i) ≤ ∑ i ∈ range j, a i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => (ha i).1.le)
    refine le_trans ?_ (hf j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (ha j).2.le))
    rw [sum_range_succ, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hm
    linarith only [mul_nonneg (ha j).1.le (sub_nonneg.mpr hs)]

private theorem persists_from_step {f : ℕ → ℝ} (ha : Inside a) (hs : Summable a)
    (hf : ∀ k, (1-a k) * f k ≤ f (k+1)) (h0 : 0 < f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ f k := by
  have hpos (j : ℕ) : 0 < f j := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      exact (mul_pos (sub_pos.mpr (ha j).2) ih).trans_le (hf j)
  have hlt : (∑' i, a i) - 1/2 < ∑' i, a i := sub_lt_self _ (by norm_num)
  obtain ⟨m, hm⟩ := (hs.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hlt)).exists
  refine ⟨1/2 * f m, mul_pos (by norm_num) (hpos m), ?_⟩
  filter_upwards [eventually_ge_atTop m] with j hj
  refine le_trans ?_ (lower_from_step ha hf m j hj (hpos m).le)
  apply mul_le_mul_of_nonneg_right _ (hpos m).le
  change (∑' i, a i) - 1/2 < ∑ i ∈ range m, a i at hm
  linarith only [hm, hs.sum_le_tsum (range j) (fun i _ => (ha i).1.le)]

/-- Finite tail estimate, valid even before imposing summability. -/
theorem spread_lower (hn : 2 ≤ n) (hp : Rule n a p) (ha : Inside a) (z : E)
    (m j : ℕ) (hj : m ≤ j) :
    (1 - ((∑ i ∈ range j, a i) - (∑ i ∈ range m, a i))) * spread n p z m ≤
      spread n p z j :=
  lower_from_step ha (spread_step hn hp ha z) m j hj (spread_nonneg n p z m)

/-- If the coefficients are summable, positive initial spread stays
bounded away from zero on some entire tail. -/
theorem spread_persists (hn : 2 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hs : Summable a) (z : E) (h0 : 0 < spread n p z 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ spread n p z k :=
  persists_from_step ha hs (spread_step hn hp ha z) h0

/-- The only convergent walks with summable strictly interior fractions
are the constant ones. No completeness assumption is necessary. -/
theorem summable_limit_iff (hn : 2 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hs : Summable a) (z : E) :
    Tendsto p atTop (𝓝 z) ↔ ∀ i, p i = z := by
  constructor
  · intro ht
    have hz : Tendsto (spread n p z) atTop (𝓝 0) := by
      have hdist : Tendsto (fun i => dist (p i) z) atTop (𝓝 0) := by
        simpa only [dist_self] using ht.dist (tendsto_const_nhds (x := z))
      simpa only [spread, Function.comp_def, sum_const_zero] using
        tendsto_finset_sum (range n) (fun i _ => hdist.comp (tendsto_add_atTop_nat i))
    have hz0 : spread n p z 0 ≤ 0 := by
      by_contra! h
      obtain ⟨c, hc, he⟩ := spread_persists hn hp ha hs z h
      exact (not_le.mpr hc) (ge_of_tendsto hz he)
    have hinit : ∀ i < n, p i = z := by
      intro i hi
      have hd := single_le_sum (f := fun j => dist (p j) z) (s := range n)
        (fun _ _ => dist_nonneg) (mem_range.mpr hi)
      simp only [spread, zero_add] at hz0
      exact dist_eq_zero.mp (le_antisymm (hd.trans hz0) dist_nonneg)
    exact congrFun (unique hn hp (constant_rule n a z) hinit)
  · intro he
    rw [show p = (fun _ => z) from funext he]
    exact tendsto_const_nhds

theorem summable_obstruction (hn : 2 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hs : Summable a) {i j : ℕ} (hne : p i ≠ p j) (z : E) :
    ¬ Tendsto p atTop (𝓝 z) := by
  intro ht
  have h := (summable_limit_iff hn hp ha hs z).mp ht
  exact hne ((h i).trans (h j).symm)

/-- In complete spaces the nonconstant walk must have infinite length, even
after discarding any finite number of initial strokes. -/
theorem infinite_length [CompleteSpace E] (hn : 2 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hs : Summable a) {i j : ℕ} (hne : p i ≠ p j) (m : ℕ) :
    ¬ Summable (fun k => ‖p (m+k) - p (m+k+1)‖) := by
  intro h
  have hfull : Summable (fun k => dist (p k) (p (k+1))) := by
    rw [← summable_nat_add_iff m]
    simpa only [dist_eq_norm, Nat.add_comm m] using h
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (f := p) hfull)
  exact summable_obstruction hn hp ha hs hne z hz

/-- All subsequent points remain in every closed ball about zero containing the seeds. -/
theorem bounded_walk (hn : 2 ≤ n) (hp : Rule n a p) (ha : Inside a)
    {R : ℝ} (hR : ∀ i < n, ‖p i‖ ≤ R) (k : ℕ) : ‖p k‖ ≤ R := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < n
    · exact hR k hk
    let i := k-n
    have hi : i+n = k := by unfold i; omega
    have h₀ := ih i (by omega)
    have h₁ := ih (i+1) (by omega)
    rw [← hi, hp i]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ha i).2.le),
      Real.norm_of_nonneg (ha i).1.le]
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (ha i).2.le),
      mul_le_mul_of_nonneg_left h₁ (ha i).1.le]

/-- Despite failure of convergence in the original order, every fixed residue
class has finite total variation. -/
theorem residue_variation (hn : 2 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hs : Summable a) (m : ℕ) :
    Summable (fun k : ℕ => dist (p (m+k*n)) (p (m+k.succ*n))) := by
  let R := ∑ i ∈ range n, ‖p i‖
  have hR (i : ℕ) : ‖p i‖ ≤ R := by
    refine bounded_walk hn hp ha ?_ i
    exact fun j hj => single_le_sum (f := fun k => ‖p k‖) (s := range n)
      (fun _ _ => norm_nonneg _) (mem_range.mpr hj)
  have hu : Function.Injective (fun k => m+k*n) := by
    intro i j hij
    exact mul_right_cancel₀ (show n ≠ 0 by omega) (Nat.add_left_cancel hij)
  refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) ?_ ((hs.comp_injective hu).mul_right (2*R))
  intro k
  change dist (p (m+k*n)) (p (m+k.succ*n)) ≤ a (m+k*n) * (2*R)
  rw [Nat.succ_mul, ← Nat.add_assoc, update_distance hp ha]
  apply mul_le_mul_of_nonneg_left _ (ha _).1.le
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith only [hR (m+k*n), hR (m+k*n+1)])

/-- Each residue subsequence converges in a complete space. -/
theorem residue_limit [CompleteSpace E] (hn : 2 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hs : Summable a) (m : ℕ) :
    ∃ z, Tendsto (fun k : ℕ => p (m+k*n)) atTop (𝓝 z) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (f := fun k => p (m+k*n)) (residue_variation hn hp ha hs m))

end Metric

section LimitingPolygon
open Midpoint
variable {p : ℕ → ℂ}

/-- A common lower bound for the clockwise signed double area of every
ordered triple of the current polygon. -/
def AreaFloor (n : ℕ) (p : ℕ → ℂ) (k : ℕ) (d : ℝ) : Prop :=
  ∀ i j l, k ≤ i → i < j → j < l → l < k+n → d ≤ area (p i) (p j) (p l)

private theorem seed_floor (hn : 3 ≤ n) (h : Clockwise n p 0) :
    ∃ d : ℝ, 0 < d ∧ AreaFloor n p 0 d := by
  let s := ((range n) ×ˢ ((range n) ×ˢ (range n))).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  let f (t : ℕ × ℕ × ℕ) := area (p t.1) (p t.2.1) (p t.2.2)
  have hne : s.Nonempty := by
    refine ⟨(0,1,2), ?_⟩
    simp only [s, mem_filter, mem_product, mem_range]
    omega
  obtain ⟨t, ht, htmin⟩ := exists_min_image s f hne
  refine ⟨f t, ?_, ?_⟩
  · simp only [s, mem_filter, mem_product, mem_range] at ht
    exact h t.1 t.2.1 t.2.2 (by omega) (by omega) (by omega) (by omega)
  · intro i j l _ hj hl hlt
    apply htmin (i,j,l)
    simp only [s, mem_filter, mem_product, mem_range]
    omega

private theorem rotate_cut (u v x y : ℂ) (t : ℝ) :
    area u v ((1-t) • x + t • y) = (1-t) * area x u v + t * area y u v := by
  have hr (w : ℂ) : area u v w = area w u v := by simp [area, wedge]; ring
  rw [← hr x, ← hr y]
  unfold area
  rw [show (1-t) • x + t • y - u = (1-t) • (x-u) + t • (y-u) by module,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- A single cut retains at least the fraction 1−a(k) of the least
signed double area. A disappearing vertex is the sole case to check. -/
theorem floor_step (hp : Rule n a p) (ha : Inside a) {k : ℕ} {d : ℝ}
    (hd : 0 ≤ d) (h : AreaFloor n p k d) :
    AreaFloor n p (k+1) ((1-a k)*d) := by
  intro i j l hi hj hl hlt
  by_cases hlt' : l < k+n
  · exact (mul_le_of_le_one_left hd (sub_le_self _ (ha k).1.le)).trans
      (h i j l (by omega) hj hl hlt')
  rw [show l = k+n by omega, hp k, rotate_cut]
  have hv : 0 ≤ area (p (k+1)) (p i) (p j) := by
    by_cases hi' : i = k+1
    · rw [hi']
      simp [area, wedge]
    exact hd.trans (h (k+1) i j (by omega) (by omega) hj (by omega))
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (h k i j le_rfl (by omega) hj (by omega)) (sub_pos.mpr (ha k).2).le)
    (mul_nonneg (ha k).1.le hv)

/-- Under summability the ordered triangles all retain a common, strictly
positive lower bound, even arbitrarily far along the path. -/
theorem persistent_areas (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hs : Summable a) (h : Clockwise n p 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, AreaFloor n p k c := by
  obtain ⟨d, hd, hseed⟩ := seed_floor hn h
  let f (k : ℕ) := d * ∏ i ∈ range k, (1-a i)
  have hzero : f 0 = d := by simp [f]
  have hnext (k : ℕ) : f (k+1) = (1-a k) * f k := by
    unfold f
    rw [prod_range_succ]
    ring
  have hf (k : ℕ) : 0 < f k ∧ AreaFloor n p k (f k) := by
    induction k with
    | zero => rw [hzero]; exact ⟨hd, hseed⟩
    | succ k ih =>
      rw [hnext]
      exact ⟨mul_pos (sub_pos.mpr (ha k).2) ih.1, floor_step hp ha ih.1.le ih.2⟩
  obtain ⟨c, hc, he⟩ := persists_from_step (f := f) ha hs (fun k => (hnext k).ge) (hf 0).1
  refine ⟨c, hc, ?_⟩
  filter_upwards [he] with k hk
  exact fun i j l hi hj hl hlt => hk.trans ((hf k).2 i j l hi hj hl hlt)

private theorem triple_limit {f g u : ℕ → ℂ} {x y z : ℂ}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun k => area (f k) (g k) (u k)) atTop (𝓝 (area x y z)) := by
  have hr {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) :
      Tendsto (fun k => (v k).re) atTop (𝓝 w.re) :=
    (Complex.continuous_re.tendsto w).comp hv
  have hi {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) :
      Tendsto (fun k => (v k).im) atTop (𝓝 w.im) :=
    (Complex.continuous_im.tendsto w).comp hv
  exact ((hi (hg.sub hf)).mul (hr (hu.sub hf))).sub ((hr (hg.sub hf)).mul (hi (hu.sub hf)))

/-- The residue limits describe a periodic, strictly convex n-gon in the
original orientation. In particular the n different residues have distinct limits. -/
theorem limiting_polygon (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hs : Summable a) (h : Clockwise n p 0) :
    ∃ q : ℕ → ℂ, (∀ i, Tendsto (fun k : ℕ => p (i+k*n)) atTop (𝓝 (q i))) ∧
      (∀ i, q (i+n) = q i) ∧ Clockwise n q 0 := by
  choose q hq using residue_limit (by omega : 2 ≤ n) hp ha hs
  refine ⟨q, hq, ?_, ?_⟩
  · intro i
    apply tendsto_nhds_unique (hq (i+n))
    have e (k : ℕ) : i + (k+1)*n = i+n+k*n := by ring
    simpa only [Function.comp_def, e] using (hq i).comp (tendsto_add_atTop_nat 1)
  · obtain ⟨c, hc, he⟩ := persistent_areas hn hp ha hs h
    have ht : Tendsto (fun k : ℕ => k*n) atTop atTop := by
      refine tendsto_atTop.2 (fun b => ?_)
      filter_upwards [eventually_ge_atTop b] with k hk
      exact hk.trans (le_mul_of_one_le_right (Nat.zero_le k) (by omega))
    intro i j l hi hj hl hlt
    apply hc.trans_le
    apply ge_of_tendsto (triple_limit (hq i) (hq j) (hq l))
    filter_upwards [ht.eventually he] with k hk
    exact hk (i+k*n) (j+k*n) (l+k*n) (by omega) (by omega) (by omega) (by omega)

end LimitingPolygon

/-- The example uses geometrically decreasing interior fractions. -/
def tiny (k : ℕ) : ℝ := (1/2 : ℝ) ^ (k+4)

theorem tiny_inside : Inside tiny := by
  intro k
  unfold tiny
  exact ⟨pow_pos (by norm_num) _, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

theorem tiny_mass : HasSum tiny (1/8) := by
  have he : tiny = fun k : ℕ => (1/2 : ℝ)^k * (1/2 : ℝ)^4 := by
    funext k
    exact pow_add (1/2 : ℝ) k 4
  rw [he, show (1/8 : ℝ) = 2 * ((1/2 : ℝ)^4) by norm_num]
  exact hasSum_geometric_two.mul_right ((1/2 : ℝ)^4)

/-- Exactly the original square as seed, with only the fractions changed. -/
def counter : ℕ → ℂ := walk 4 (by decide) tiny Midpoint.square

theorem counter_rule : Rule 4 tiny counter := walk_rule _ _ _

theorem counter_initial :
    counter 0 = ⟨-1,-1⟩ ∧ counter 1 = ⟨-1,1⟩ ∧
    counter 2 = ⟨1,1⟩ ∧ counter 3 = ⟨1,-1⟩ := by
  unfold counter
  rw [walk_initial _ _ _ (by decide : 0 < 4), walk_initial _ _ _ (by decide : 1 < 4),
      walk_initial _ _ _ (by decide : 2 < 4), walk_initial _ _ _ (by decide : 3 < 4)]
  exact Midpoint.square_initial

theorem counter_clockwise : Midpoint.Clockwise 4 counter 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := counter_initial
  intro i j l hi hj hl ht
  have hi' : i ≤ 1 := by omega
  have hj' : j ≤ 2 := by omega
  have hl' : l ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases l <;>
    norm_num [h0,h1,h2,h3,Midpoint.area,Midpoint.wedge]

private theorem counter_distinct : counter 0 ≠ counter 1 := by
  intro e
  rw [counter_initial.1, counter_initial.2.1] at e
  have he := congrArg Complex.im e
  norm_num at he

theorem counter_diverges (z : ℂ) : ¬ Tendsto counter atTop (𝓝 z) :=
  summable_obstruction (by decide) counter_rule tiny_inside tiny_mass.summable counter_distinct z

theorem counter_infinite :
    ¬ Summable (fun k => ‖counter (3+k) - counter (3+k+1)‖) :=
  infinite_length (by decide) counter_rule tiny_inside tiny_mass.summable counter_distinct 3

theorem counter_residue (m : ℕ) :
    ∃ z, Tendsto (fun k : ℕ => counter (m+k*4)) atTop (𝓝 z) :=
  residue_limit (by decide) counter_rule tiny_inside tiny_mass.summable m

theorem counter_polygon :
    ∃ q : ℕ → ℂ, (∀ i, Tendsto (fun k : ℕ => counter (i+k*4)) atTop (𝓝 (q i))) ∧
      (∀ i, q (i+4) = q i) ∧ Midpoint.Clockwise 4 q 0 :=
  limiting_polygon (by decide) counter_rule tiny_inside tiny_mass.summable counter_clockwise

end Spiral
end

/-! # Exact local and uniform criteria -/
noncomputable section
open Midpoint
namespace Spiral

variable {n i : ℕ} {p q : ℕ → ℂ} {a c : ℕ → ℝ}

theorem law_of_front (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hf : Front n p i) : Law n a p i :=
  fun _ hj s _ ht => front_contact_iff hn hp ha hf hj s ht

/-- No global ordering is required. Reflection accounts for the two possible sides. -/
theorem local_iff (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a) :
    Law n a p i ↔ Front n p i ∨ Front n (mirror ∘ p) i := by
  refine ⟨law_side hn, ?_⟩
  rintro (h|h)
  · exact law_of_front hn hp ha h
  exact mirror_law.mp (law_of_front hn (mirror_rule hp) ha h)

theorem weak_iff (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hw : Weak n p 0) (i : ℕ) : Law n a p i ↔ Front n p i := by
  refine ⟨fun h => ?_, law_of_front hn hp ha⟩
  rcases law_side hn h with hf|hf
  · exact hf
  have h₁ := hf (i+2) le_rfl (by omega)
  have h₂ := weak_windows hp ha hw i i (i+1) (i+2) le_rfl (by omega) (by omega) (by omega)
  simp [area, wedge, mirror] at h₁ h₂
  exfalso
  linarith

theorem two_checks (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hw : Weak n p 0) (i : ℕ) : Law n a p i ↔
      0 < area (p i) (p (i+1)) (p (i+2)) ∧
      0 < area (p i) (p (i+1)) (p (i+n-1)) :=
  (weak_iff hn hp ha hw i).trans (front_test hn hp ha hw i)

theorem pattern_law (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hq : Rule n c q) (hc : Inside c) (hv : Weak n q 0)
    (hs : SamePattern n p q 0) (i : ℕ) : Law n a p i ↔ Law n c q i := by
  rw [weak_iff hn hp ha hw i, weak_iff hn hq hc hv i]
  exact pattern_front hp ha hw hq hc hv hs i

theorem late_law (hn : 4 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hw : Weak n p 0) (hr : Rich p 0 n) (hi : (n-2)^2 ≤ i) : Law n a p i :=
  law_of_front (by omega) hp ha (late_front hn hp ha hw hr hi)

/-- A single choice of initial list works against every schedule. -/
theorem last_failure (hn : 4 ≤ n) (ha : Inside a) :
    ∃ p, Rule n a p ∧ Weak n p 0 ∧ Rich p 0 n ∧
      ∃ i, i+1 = (n-2)^2 ∧ ¬ Law n a p i := by
  have hn' : 2 ≤ n := by omega
  let w := Spiral.walk n hn' a extremal
  have hs (k : ℕ) (hk : k < n) : w k = extremal k := Spiral.walk_initial hn' a extremal hk
  have hp : Rule n a w := Spiral.walk_rule hn' a extremal
  obtain ⟨hw,hr⟩ := extremal_seed hn hs
  obtain ⟨i,j,hi,_,hj,he⟩ := premature_contact hn hp hs
  refine ⟨w,hp,hw,hr,i,hi,?_⟩
  intro h
  rcases (h j hj 0 1 ⟨zero_le_one, le_rfl⟩).mp he with hh|hh|hh
  · exact zero_ne_one hh.2.1
  · exact (ha i).1.ne hh.2.1
  exact (ha i).1.ne hh.2.1

/-- The optimal uniform threshold, with the schedule fixed in advance. -/
theorem sharp_threshold (hn : 4 ≤ n) (ha : Inside a) (m : ℕ) :
    (∀ p : ℕ → ℂ, Rule n a p → Weak n p 0 → Rich p 0 n →
      ∀ i ≥ m, Law n a p i) ↔ (n-2)^2 ≤ m := by
  constructor
  · intro h
    obtain ⟨w,hp,hw,hr,i,hi,hbad⟩ := last_failure hn ha
    by_contra hlt
    exact hbad (h w hp hw hr i (by omega))
  exact fun hm _ hp hw hr _ hi => late_law hn hp ha hw hr (hm.trans hi)

theorem triangle_law (hp : Rule 3 a p) (ha : Inside a) (hr : Rich p 0 3) (i : ℕ) :
    Law 3 a p i := by
  have ht : Clockwise 3 p 0 := by
    obtain ⟨u,v,w,hu,hv,hw,he,h⟩ := hr
    intro j k l hj hk hl hm
    rwa [show j = u by omega, show k = v by omega, show l = w by omega]
  exact law_of_front (by decide) hp ha (clockwise_front hp ha ht i)

theorem midpoint_rule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ℕ → E} (h : Follows n z) : Rule n (fun _ => 1/2) z := by
  intro k
  rw [h k]
  module

theorem counter_contact (i : ℕ) : Law 4 tiny counter i :=
  law_of_front (by decide) counter_rule tiny_inside
    (clockwise_front counter_rule tiny_inside counter_clockwise i)

end Spiral
end

noncomputable section
open Midpoint Filter Topology
namespace Spiral
variable {n i : ℕ} {p : ℕ → ℂ} {a : ℕ → ℝ}

/-- In pen numbering, the first added stroke is e(n−1) and has number 1. -/
theorem pen_threshold (hn : 4 ≤ n) (ha : Inside a) (t : ℕ) :
    (∀ p : ℕ → ℂ, Rule n a p → Weak n p 0 → Rich p 0 n →
      ∀ i ≥ n-2+t, Law n a p i) ↔ (n-2)*(n-3) ≤ t := by
  rw [sharp_threshold hn ha]
  have h : (n-2)^2 = n-2+(n-2)*(n-3) := by
    rw [sq]
    have e : n-2 = 1+(n-3) := by omega
    calc
      _ = (n-2)*(1+(n-3)) := congrArg ((n-2) * ·) e
      _ = _ := by ring
  rw [h, Nat.add_le_add_iff_left]

/-- Even limits of points chosen anywhere along successively later edges
stay strictly on the same side of a supporting line. -/
theorem cluster_side (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hf : Front n p i) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : Tendsto (fun k => segmentPoint p (s k) (t k)) atTop (𝓝 z)) :
    0 < area (p i) (p (i+1)) z := by
  obtain ⟨d, hd, h⟩ := front_tail_segment_height hn hp ha hf
  apply hd.trans_le
  apply ge_of_tendsto (triple_limit tendsto_const_nhds tendsto_const_nhds hz)
  filter_upwards [hs.eventually (eventually_ge_atTop (i+n+1))] with k hk
  exact h (s k) hk (t k) (ht k)

end Spiral
end

/-! # Rigidity at the last possible failure -/
noncomputable section
open Midpoint
namespace Spiral
variable {p : ℕ → ℂ} {a : ℕ → ℝ} {n : ℕ}

def TailChange (n : ℕ) (p : ℕ → ℂ) : Prop := ∃ r, 2 ≤ r ∧ r+1 < n ∧ p r ≠ p (r+1)

private theorem param_area (p : ℕ → ℂ) (r : ℕ) (x y z : ℝ) :
    area (segmentPoint p r x) (segmentPoint p r y) (segmentPoint p r z) = 0 := by
  simp [area, wedge, segmentPoint]
  ring

theorem rich_second (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hr : Rich p 0 n) (hd : TailChange n p) : Rich p 2 (n-1) := by
  obtain ⟨r,hr₀,hr₁,hr₂⟩ := hd
  by_contra bad
  have hind (j : ℕ) (hj : j < n) : area (p r) (p (r+1)) (p j) = 0 := by
    by_cases hl : j < r
    · rw [rotate_area]
      apply le_antisymm _ (hw j r (r+1) (by omega) hl (by omega) (by omega))
      apply not_lt.mp
      intro hj'
      by_cases h : 2 ≤ j
      · exact bad ⟨j,r,r+1,h,hl,by omega,by omega,hj'⟩
      have he : 0 < area (p r) (p (r+1)) (p (0+n)) :=
        push_triple hp ha hw hj' (by omega) (by omega) (by omega) (by omega) (by omega)
      exact bad ⟨r,r+1,0+n,hr₀,by omega,by omega,by omega,he⟩
    by_cases h : j = r
    · rw [h]; simp [area]
    by_cases h' : j = r+1
    · rw [h']; simp [area, wedge, mul_comm]
    apply le_antisymm _ (hw r (r+1) j (by omega) (by omega) (by omega) (by omega))
    exact not_lt.mp (fun hx => bad ⟨r,r+1,j,hr₀,by omega,by omega,by omega,hx⟩)
  obtain ⟨i,j,k,_,hj,hk,he,h⟩ := hr
  obtain ⟨s,hs⟩ := flat_param hr₂ (hind i (by omega))
  obtain ⟨t,ht⟩ := flat_param hr₂ (hind j (by omega))
  obtain ⟨u,hu⟩ := flat_param hr₂ (hind k (by omega))
  rw [← hs, ← ht, ← hu, param_area] at h
  exact (lt_irrefl _ h)

theorem changed_turn (hn : 4 ≤ n) (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0)
    (hr : Rich p 0 n) (hd : TailChange n p) :
    0 < area (p (2+(n-4)*n)) (p (3+(n-4)*n)) (p (4+(n-4)*n)) := by
  have sweeps (m : ℕ) (hm : m ≤ n-4) : Rich p (2+m*n) (n-1-m) := by
    induction m with
    | zero => simpa using rich_second hp ha hw hr hd
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      apply rich_shorter hp ha hw (by omega) (by omega)
      rw [show n-1-(m+1)+1 = n-1-m by omega]
      exact ih (by omega)
  obtain ⟨i,j,k,hi,hj,hk,he,h⟩ := sweeps (n-4) le_rfl
  rwa [show i = 2+(n-4)*n by omega, show j = 3+(n-4)*n by omega,
    show k = 4+(n-4)*n by omega] at h

/-- Exactly the seeds with a constant suffix from index two attain the worst delay. -/
theorem last_iff (hn : 4 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hw : Weak n p 0) (hr : Rich p 0 n) {i : ℕ} (hi : i+1 = (n-2)^2) :
    Law n a p i ↔ TailChange n p := by
  rw [threshold_formula hn] at hi
  constructor
  · intro h
    by_contra hbad
    have hrep (r : ℕ) (hr : 2 ≤ r) (hr' : r < n) : p r = p 2 := by
      induction r, hr using Nat.le_induction with
      | base => rfl
      | succ r hr ih =>
        have he : p r = p (r+1) := by
          by_contra hu
          exact hbad ⟨r,hr,hr',hu⟩
        exact he.symm.trans (ih (by omega))
    have h₁ := repeat_sweeps hp hrep (n-4) 2 (by omega) (by omega)
    have h₂ := repeat_sweeps hp hrep (n-4) 3 (by omega) (by omega)
    rw [show 2+(n-4)*n = i-1 by omega] at h₁
    rw [show 3+(n-4)*n = i by omega] at h₂
    have hf := ((two_checks (by omega) hp ha hw i).mp h).2
    have he : p (i+n-1) = p i := by
      rw [show i+n-1=i-1+n by omega, hp (i-1), show i-1+1=i by omega,h₁,h₂]
      module
    rw [he] at hf
    simp [area] at hf
  intro hd
  apply (two_checks (by omega) hp ha hw i).mpr
  refine ⟨late_turn hn hp ha hw hr (by omega),?_⟩
  have h := changed_turn hn hp ha hw hr hd
  rw [show 2+(n-4)*n = i-1 by omega, show 3+(n-4)*n = i by omega,
      show 4+(n-4)*n = i+1 by omega] at h
  rw [show i+n-1=i-1+n by omega]
  exact push_triple hp ha hw h le_rfl (by omega) (by omega) (by omega) (by omega)

end Spiral
end

/-!
# A late failure with no repeated seed vertices

One vertex lies below the real axis. The rest are distinct points of that
axis in increasing order. Every sweep shortens the surviving straight
portion by just one point, independently of the division coefficients.
-/
noncomputable section
open Midpoint
namespace Spiral

variable {n : ℕ} {a : ℕ → ℝ} {p : ℕ → ℂ}

def Different (n : ℕ) (p : ℕ → ℂ) : Prop :=
  ∀ i j : ℕ, i < j → j < n → p i ≠ p j

def axisSeed (i : ℕ) : ℂ := ⟨(i : ℝ), if i = 0 then -1 else 0⟩

private theorem axis_seed_area {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    area (axisSeed i) (axisSeed j) (axisSeed k) = if i = 0 then (k : ℝ) - j else 0 := by
  by_cases hi : i = 0 <;>
    simp [axisSeed, area, wedge, hi, show j ≠ 0 by omega, show k ≠ 0 by omega]

theorem distinct_seed (hn : 4 ≤ n) (hs : ∀ i < n, p i = axisSeed i) :
    Weak n p 0 ∧ Rich p 0 n ∧ Different n p := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k _ hij hjk hk
    rw [hs i (by omega), hs j (by omega), hs k (by omega), axis_seed_area hij hjk]
    split
    · exact sub_nonneg.mpr (by exact_mod_cast hjk.le)
    · exact le_rfl
  · refine ⟨0, 1, 2, by omega, by omega, by omega, by omega, ?_⟩
    rw [hs 0 (by omega), hs 1 (by omega), hs 2 (by omega),
      axis_seed_area (by decide : 0 < 1) (by decide : 1 < 2)]
    norm_num
  · intro i j hij hj e
    rw [hs i (by omega), hs j hj] at e
    have hr : (i : ℝ) = (j : ℝ) := congrArg Complex.re e
    exact (ne_of_lt (by exact_mod_cast hij : (i : ℝ) < j)) hr

private theorem axis_step (hp : Rule n a p) (i : ℕ)
    (hi : (p i).im = 0) (hj : (p (i+1)).im = 0) : (p (i+n)).im = 0 := by
  rw [hp i, Complex.add_im, Complex.smul_im, Complex.smul_im, hi, hj, smul_zero,
    smul_zero, add_zero]

/-- The block of points on the real axis survives for the full sweep count. -/
theorem axis_sweeps (hp : Rule n a p) (hr : ∀ i, 1 ≤ i → i < n → (p i).im = 0)
    (m j : ℕ) (hj : 1 ≤ j) (hj' : j + m < n) : (p (j+m*n)).im = 0 := by
  induction m generalizing j with
  | zero => simpa using hr j hj (by omega)
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    apply axis_step hp _ (ih j hj (by omega))
    rw [show j+m*n+1 = j+1+m*n by omega]
    exact ih (j+1) (by omega) (by omega)

/-- Distinct vertices do not prevent failure at edge (n−2)²−2.
The witness works for every strictly interior schedule. -/
theorem distinct_failure (hn : 4 ≤ n) (ha : Inside a) :
    ∃ p, Rule n a p ∧ Weak n p 0 ∧ Rich p 0 n ∧ Different n p ∧
      ∃ i, i+2 = (n-2)^2 ∧ ¬ Law n a p i := by
  have hn' : 2 ≤ n := by omega
  let w := Spiral.walk n hn' a axisSeed
  have hs (k : ℕ) (hk : k < n) : w k = axisSeed k := Spiral.walk_initial hn' a axisSeed hk
  have hp : Rule n a w := Spiral.walk_rule hn' a axisSeed
  obtain ⟨hw, hr, hd⟩ := distinct_seed hn hs
  have haxis : ∀ j, 1 ≤ j → j < n → (w j).im = 0 := by
    intro j hj hj'
    rw [hs j hj']
    simp [axisSeed, show j ≠ 0 by omega]
  let i := 2+(n-4)*n
  have h₁ : (w (i-1)).im = 0 := by
    rw [show i-1 = 1+(n-4)*n by omega]
    exact axis_sweeps hp haxis (n-4) 1 (by omega) (by omega)
  have h₂ : (w i).im = 0 := axis_sweeps hp haxis (n-4) 2 (by omega) (by omega)
  have h₃ : (w (i+1)).im = 0 := by
    rw [show i+1 = 3+(n-4)*n by omega]
    exact axis_sweeps hp haxis (n-4) 3 (by omega) (by omega)
  have h₄ : (w (i+n-1)).im = 0 := by
    rw [show i+n-1 = i-1+n by omega]
    apply axis_step hp _ h₁
    rwa [show i-1+1 = i by omega]
  refine ⟨w, hp, hw, hr, hd, i, by rw [threshold_formula hn]; omega, ?_⟩
  intro hlaw
  have hpos := ((two_checks (by omega) hp ha hw i).mp hlaw).2
  simp [area, wedge, h₂, h₃, h₄] at hpos

end Spiral
end

noncomputable section
namespace Spiral

/-- Distinct seed vertices (allowing collinearity) improve the exact threshold by one. -/
theorem distinct_threshold {n : ℕ} {a : ℕ → ℝ} (hn : 4 ≤ n) (ha : Inside a) (m : ℕ) :
    (∀ p : ℕ → ℂ, Rule n a p → Weak n p 0 → Rich p 0 n → Different n p →
      ∀ i ≥ m, Law n a p i) ↔ (n-2)^2 ≤ m+1 := by
  constructor
  · intro h
    obtain ⟨w,hp,hw,hr,hd,i,hi,hbad⟩ := distinct_failure hn ha
    by_contra hlt
    exact hbad (h w hp hw hr hd i (by omega))
  intro hm p hp hw hr hd i hi
  by_cases h : (n-2)^2 ≤ i
  · exact late_law hn hp ha hw hr h
  apply (last_iff hn hp ha hw hr (i := i) (by omega)).mpr
  exact ⟨2,le_rfl,by omega,hd 2 3 (by omega) (by omega)⟩

end Spiral
end

noncomputable section
open Midpoint Filter Topology
namespace Spiral

/-- One minimizing vertex gives the sharp bound for all later closed strokes
and for every subsequential limit of points on those strokes. -/
theorem attained_clearance {n i : ℕ} {p : ℕ → ℂ} {a : ℕ → ℝ}
    (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a) (hf : Front n p i) :
    ∃ m, i+n+1 ≤ m ∧ m ≤ i+2*n ∧ 0 < area (p i) (p (i+1)) (p m) ∧
    (∀ j ≥ i+n+1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      area (p i) (p (i+1)) (p m) ≤ area (p i) (p (i+1)) (segmentPoint p j t)) ∧
    (∀ (s : ℕ → ℕ) (t : ℕ → ℝ) (z : ℂ), Tendsto s atTop atTop →
      (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun k => segmentPoint p (s k) (t k)) atTop (𝓝 z) →
      area (p i) (p (i+1)) (p m) ≤ area (p i) (p (i+1)) z) := by
  obtain ⟨m,hl,hu,hd,hmin⟩ := front_tail_minimum hn hp ha hf
  have hstep (j : ℕ) (hj : i+n+1 ≤ j) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      area (p i) (p (i+1)) (p m) ≤ area (p i) (p (i+1)) (segmentPoint p j t) := by
    rw [area_on_segment]
    exact blend_lower_bound ht (hmin j hj) (hmin (j+1) (by omega))
  refine ⟨m,hl,by omega,hd,hstep,?_⟩
  intro s t z hs ht hz
  apply ge_of_tendsto (triple_limit tendsto_const_nhds tendsto_const_nhds hz)
  filter_upwards [hs.eventually (eventually_ge_atTop (i+n+1))] with k hk
  exact hstep (s k) hk (t k) (ht k)

end Spiral
end

/-! # Detecting every failure on the actual strokes at the scheduled return -/
noncomputable section
open Midpoint Filter Topology
namespace Spiral

variable {n i : ℕ} {p : ℕ → ℂ} {a : ℕ → ℝ}

/-- The contact table with both parameters confined to the actual strokes. -/
def SegmentLaw (n : ℕ) (a : ℕ → ℝ) (p : ℕ → ℂ) (i : ℕ) : Prop :=
  ∀ j : ℕ, i < j → ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
    (segmentPoint p i s = segmentPoint p j t ↔
      (j = i+1 ∧ s = 1 ∧ t = 0) ∨ (j = i+n ∧ s = a i ∧ t = 0) ∨
      (j+1 = i+n ∧ s = a i ∧ t = 1))

/-- A nonzero old edge with no interior-parameter meeting at either return stroke. -/
def CleanReturn (n : ℕ) (p : ℕ → ℂ) (i : ℕ) : Prop :=
  p i ≠ p (i+1) ∧ ∀ j : ℕ, j+1 = i+n ∨ j = i+n →
    ∀ s t : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      segmentPoint p i s ≠ segmentPoint p j t

theorem law_implies_segment (h : Law n a p i) : SegmentLaw n a p i :=
  fun j hj s t _ ht => h j hj s t ht

theorem segment_implies_clean (hn : 3 ≤ n) (h : SegmentLaw n a p i) : CleanReturn n p i := by
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · intro he
    have e : segmentPoint p i 0 = segmentPoint p (i+1) 0 := by simp [segmentPoint, he]
    rcases (h (i+1) (by omega) 0 0 hz hz).mp e with hu|hu|hu
    · exact zero_ne_one hu.2.1
    · omega
    · exact zero_ne_one hu.2.2
  intro j hj s t hs ht he
  rcases (h j (by omega) s t ⟨hs.1.le,hs.2.le⟩ ⟨ht.1.le,ht.2.le⟩).mp he with hu|hu|hu
  · exact ht.1.ne' hu.2.2
  · exact ht.1.ne' hu.2.2
  · exact ht.2.ne hu.2.2

/-- A collinear stroke touching an interior point of an edge stays on the
open edge for all sufficiently small positive parameters from that end. -/
private theorem along_line {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hd : p i ≠ p (i+1)) {x : ℂ} (he : area (p i) (p (i+1)) x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (0:ℝ) ε, t < 1 ∧
      ∃ s ∈ Set.Ioo (0:ℝ) 1, segmentPoint p i s = (1-t) • segmentPoint p i u + t • x := by
  obtain ⟨v, hv⟩ := flat_param hd he
  have hc : Continuous (fun t : ℝ => (1-t)*u+t*v) := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝 0, t < 1 ∧ (1-t)*u+t*v ∈ Set.Ioo (0:ℝ) 1 :=
    (gt_mem_nhds zero_lt_one).and
      ((hc.tendsto 0).eventually (isOpen_Ioo.mem_nhds (by simpa using hu)))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε,hε,fun t ht => ?_⟩
  have ht' : t ∈ Metric.ball (0:ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2
  obtain ⟨ht₁,hs⟩ := hb ht'
  refine ⟨ht₁,_,hs,?_⟩
  rw [← hv]
  unfold segmentPoint
  module

/-- If a noncollapsed edge fails, one of the two scheduled strokes lies on
its open segment for a whole interval of parameters beside the return. -/
theorem return_interval (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a)
    (hw : Weak n p 0) (hd : p i ≠ p (i+1)) (h : ¬ Law n a p i) :
    ∃ j : ℕ, (j+1 = i+n ∨ j = i+n) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (0:ℝ) ε, t < 1 ∧
        ∃ s ∈ Set.Ioo (0:ℝ) 1, segmentPoint p i s =
          segmentPoint p j (if j = i+n then t else 1-t) := by
  have hu : a i ∈ Set.Ioo (0:ℝ) 1 := ha i
  have wh := weak_windows hp ha hw i
  by_cases hf : 0 < area (p i) (p (i+1)) (p (i+2))
  · have hx : area (p i) (p (i+1)) (p (i+n-1)) = 0 := by
      refine le_antisymm (le_of_not_gt (fun hh => h ((two_checks hn hp ha hw i).mpr ⟨hf,hh⟩))) ?_
      exact wh i (i+1) (i+n-1) le_rfl (by omega) (by omega) (by omega)
    obtain ⟨ε,hε,hb⟩ := along_line hu hd hx
    refine ⟨i+n-1,Or.inl (by omega),ε,hε,fun t ht => ?_⟩
    obtain ⟨ht₁,s,hs,he⟩ := hb t ht
    refine ⟨ht₁,s,hs,he.trans ?_⟩
    rw [if_neg (by omega : i+n-1 ≠ i+n), ← cut_contact hp i]
    unfold segmentPoint
    rw [show i+n-1+1 = i+n by omega, sub_sub_cancel, add_comm]
  have hx : area (p i) (p (i+1)) (p (i+2)) = 0 :=
    le_antisymm (le_of_not_gt hf) (wh i (i+1) (i+2) le_rfl (by omega) (by omega) (by omega))
  have hy : area (p i) (p (i+1)) (p (i+n+1)) = 0 := by
    rw [show i+n+1=i+1+n by omega, cut_contact hp, area_on_segment,
      show i+1+1=i+2 by omega, hx]
    simp [area,wedge,mul_comm]
  obtain ⟨ε,hε,hb⟩ := along_line hu hd hy
  refine ⟨i+n,Or.inr rfl,ε,hε,fun t ht => ?_⟩
  obtain ⟨ht₁,s,hs,he⟩ := hb t ht
  refine ⟨ht₁,s,hs,he.trans ?_⟩
  rw [if_pos rfl, ← cut_contact hp i]
  rfl

theorem clean_iff_law (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0) :
    CleanReturn n p i ↔ Law n a p i := by
  refine ⟨fun hc => ?_, fun h => segment_implies_clean hn (law_implies_segment h)⟩
  by_contra h
  obtain ⟨j,hj,ε,hε,hb⟩ := return_interval hn hp ha hw hc.1 h
  obtain ⟨t,ht,ht'⟩ := exists_between hε
  obtain ⟨ht₁,s,hs,he⟩ := hb t ⟨ht,ht'⟩
  apply hc.2 j hj s _ hs _ he
  split
  · exact ⟨ht,ht₁⟩
  exact ⟨by linarith,by linarith⟩

/-- Restricting the earlier line to its actual segment loses no information
for weakly clockwise seeds, including collinearities and repeated points. -/
theorem segment_iff_law (hn : 3 ≤ n) (hp : Rule n a p) (ha : Inside a) (hw : Weak n p 0) :
    SegmentLaw n a p i ↔ Law n a p i :=
  ⟨fun h => (clean_iff_law hn hp ha hw).mp (segment_implies_clean hn h), law_implies_segment⟩

end Spiral
end

/-!
# Geometric convergence with time-dependent divisions

At every step the two coefficients are at least δ > 0. They may otherwise vary
arbitrarily. Each pair in a later window shares some weight on one earlier
point. The estimates use only the norm triangle inequality, with no need
for stationary weights.
-/

noncomputable section
open Finset Filter Topology
namespace Spiral

/-- A uniform lower bound on both contributions. -/
def UniformSplit (a : ℕ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ k, δ ≤ a k ∧ a k ≤ 1-δ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {a : ℕ → ℝ} {p : ℕ → E} {δ D : ℝ}

theorem UniformSplit.inside (ha : UniformSplit a δ) : Inside a := by
  intro k
  exact ⟨ha.1.trans_le (ha.2 k).1, lt_of_le_of_lt (ha.2 k).2 (sub_lt_self _ ha.1)⟩

theorem UniformSplit.lt_one (ha : UniformSplit a δ) : δ < 1 :=
  lt_of_le_of_lt (ha.2 0).1 (ha.inside 0).2

/-- D bounds the diameter of the window starting at k. -/
def WindowBound (n : ℕ) (p : ℕ → E) (k : ℕ) (D : ℝ) : Prop :=
  ∀ i < n, ∀ j < n, ‖p (k+i) - p (k+j)‖ ≤ D

omit [NormedSpace ℝ E] in
theorem WindowBound.nonneg (hn : 2 ≤ n) {k : ℕ} (hw : WindowBound n p k D) : 0 ≤ D := by
  simpa using hw 0 (by omega) 0 (by omega)

/-- A ball containing a window contains the whole remaining walk. -/
theorem ball_tail (hn : 2 ≤ n) (ha : Inside a) (hp : Rule n a p)
    {k : ℕ} {y : E} (hb : ∀ i < n, ‖p (k+i) - y‖ ≤ D) :
    ∀ j ≥ k, ‖p j - y‖ ≤ D := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases h : j < k+n
    · simpa only [Nat.add_sub_of_le hj] using hb (j-k) (by omega)
    let t := j-n
    have hu := ih t (by unfold t; omega) (by unfold t; omega)
    have hv := ih (t+1) (by unfold t; omega) (by unfold t; omega)
    have hs : 0 ≤ 1-a t := sub_nonneg.mpr (ha t).2.le
    rw [show j = t+n by unfold t; omega, hp t]
    rw [show (1-a t) • p t + a t • p (t+1) - y =
          (1-a t) • (p t-y) + a t • (p (t+1)-y) by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg (ha t).1.le]
    calc
      _ ≤ (1-a t)*D + a t*D :=
        add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv (ha t).1.le)
      _ = D := by ring

theorem window_tail (hn : 2 ≤ n) (ha : Inside a) (hp : Rule n a p)
    {k : ℕ} (hw : WindowBound n p k D) :
    ∀ i ≥ k, ∀ j ≥ k, ‖p i - p j‖ ≤ D := by
  intro i hi j hj
  apply ball_tail hn ha hp (k := k) _ i hi
  intro u hu
  rw [norm_sub_rev]
  exact ball_tail hn ha hp (k := k) (fun v hv => hw v hv u hu) j hj

/-- If u already has a common contribution d • z, mixing u and v with
coefficient at least δ on u preserves a contribution of (δ*d) • z. -/
private theorem mix_anchor {u v z : E} {b d : ℝ}
    (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hδb : δ ≤ 1-b)
    (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D) (hz : ‖u - d • z‖ ≤ (1-d)*D) :
    ‖(1-b) • u + b • v - (δ*d) • z‖ ≤ (1-δ*d)*D := by
  have h₀ : 0 ≤ 1-b-δ := sub_nonneg.mpr hδb
  rw [show (1-b) • u + b • v - (δ*d) • z =
         δ • (u-d • z) + (1-b-δ) • u + b • v by module]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hδ,
    Real.norm_of_nonneg h₀, Real.norm_of_nonneg hb]
  calc
    _ ≤ δ * ((1-d)*D) + (1-b-δ)*D + b*D :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hz hδ)
        (mul_le_mul_of_nonneg_left hu h₀)) (mul_le_mul_of_nonneg_left hv hb)
    _ = _ := by ring

/-- After m branch choices, the interval of indices
k+1+m(n−1), …, k+1+mn retains weight at least δ^m on p(k+1).
The estimate is valid for every center y of a ball containing the tail. -/
private theorem reach_anchor (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    {k : ℕ} {y : E} (hb : ∀ j ≥ k, ‖p j-y‖ ≤ D) (m i : ℕ) (hi : i ≤ m) :
    ‖(p (k+1 + m*(n-1) + i) - y) - (δ^m) • (p (k+1)-y)‖ ≤ (1-δ^m)*D := by
  induction m generalizing i with
  | zero =>
    have hi' : i = 0 := by omega
    simp [hi']
  | succ m ih =>
    let t := k + m*(n-1) + i
    have hkt : k ≤ t := by unfold t; omega
    have he : k+1 + m.succ*(n-1) + i = t+n := by
      unfold t
      rw [Nat.succ_mul]
      omega
    rw [he, hp t, pow_succ']
    rw [show (1-a t) • p t + a t • p (t+1) - y =
          (1-a t) • (p t-y) + a t • (p (t+1)-y) by module]
    have hu := hb t hkt
    have hv := hb (t+1) (by omega)
    by_cases h : i = 0
    · have hz := ih 0 (by omega)
      rw [show k+1 + m*(n-1) + 0 = t+1 by unfold t; omega] at hz
      have h' := mix_anchor (b := 1-a t) ha.1.le (sub_nonneg.mpr (ha.inside t).2.le)
        (by linarith only [(ha.2 t).1]) hv hu hz
      rw [sub_sub_cancel, add_comm (a t • (p (t+1)-y))] at h'
      exact h'
    · have hz := ih (i-1) (by omega)
      rw [show k+1 + m*(n-1) + (i-1) = t by unfold t; omega] at hz
      exact mix_anchor ha.1.le (ha.inside t).1.le (by linarith only [(ha.2 t).2]) hu hv hz

/-- The lag at which all pairs in the new window have a shared ancestor. -/
def mixSpan (n : ℕ) : ℕ := (n-1)^2 / 2 + 1

theorem mixSpan_pos (n : ℕ) : 0 < mixSpan n := by
  unfold mixSpan; omega

theorem mix_power_bounds (hn : 2 ≤ n) (ha : UniformSplit a δ) :
    0 < δ^(n/2) ∧ δ^(n/2) < 1 :=
  ⟨pow_pos ha.1 _, pow_lt_one₀ ha.1.le ha.lt_one (by omega)⟩

/-- Subtracting d • z leaves (1-d) times a point in every ball
containing all vertices from k onward. This avoids any dimension assumption. -/
private def CommonMass (p : ℕ → E) (k : ℕ) (x z : E) (d : ℝ) : Prop :=
  ∀ (y : E) (R : ℝ), (∀ j ≥ k, ‖p j-y‖ ≤ R) → ‖(x-y) - d • (z-y)‖ ≤ (1-d)*R

/-- The two branch depths used below are m = ⌊n/2⌋ and m−1.
We may lower the contribution at the shorter depth to the same δ^m. -/
private theorem common_mass (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    {k s : ℕ} (hs : k ≤ s) (m i : ℕ) (hi : i ≤ m) (hm : m = n/2 ∨ m+1 = n/2) :
    CommonMass p k (p (s+1+m*(n-1)+i)) (p (s+1)) (δ^(n/2)) := by
  intro y R hb
  have hb' (j : ℕ) (hj : s ≤ j) : ‖p j-y‖ ≤ R := hb j (hs.trans hj)
  have hz := reach_anchor hn ha hp hb' m i hi
  rcases hm with h | h
  · rw [← h]
    exact hz
  · have hu := hb' (s+1+m*(n-1)+i) (by omega)
    have h' := mix_anchor (b := 0) ha.1.le (by norm_num)
      (by linarith only [ha.lt_one]) hu hu hz
    rw [← h, pow_succ']
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using h'

/-- Subtract the common contribution and rescale one endpoint to use
as the center for the other endpoint. -/
private theorem pair_contraction (hn : 2 ≤ n) (ha : Inside a) (hp : Rule n a p)
    {k : ℕ} (hw : WindowBound n p k D) {d : ℝ} (hd : d < 1)
    {u v z : E} (hu : CommonMass p k u z d) (hv : CommonMass p k v z d) :
    ‖u-v‖ ≤ (1-d)*D := by
  let r := 1-d
  let y := r⁻¹ • (v - d • z)
  have hr : 0 < r := sub_pos.mpr hd
  have hy : r • y = v - d • z := smul_inv_smul₀ hr.ne' _
  have ht := window_tail hn ha hp hw
  have hb (s : ℕ) (hs : k ≤ s) : ‖p s-y‖ ≤ D := by
    apply le_of_mul_le_mul_left _ hr
    calc
      r * ‖p s-y‖ = ‖r • (p s-y)‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ = ‖(v-p s) - d • (z-p s)‖ := by
        rw [smul_sub, hy, ← norm_neg]
        congr 1
        unfold r
        module
      _ ≤ r*D := hv (p s) D (fun t ht' => ht t ht' s hs)
  calc
    _ = ‖(u-y) - d • (z-y)‖ := by
      have h : v = r • y + d • z := by rw [hy, sub_add_cancel]
      rw [h]
      congr 1
      unfold r
      module
    _ ≤ _ := hu y D hb

private theorem span_bounds (hn : 2 ≤ n) :
    ((n-1)/2)*(n-1) < mixSpan n ∧ (n/2-1)*n < mixSpan n := by
  have h₁ : 2 * (((n-1)/2)*(n-1)) ≤ (n-1)^2 := by
    rw [← Nat.mul_assoc, sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₂ : 2 * ((n/2-1)*n) ≤ (n-1)^2 := by
    rw [← Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_right n (show 2*(n/2-1) ≤ n-2 by omega))
    obtain ⟨q, rfl⟩ : ∃ q, n = q+2 := ⟨n-2, by omega⟩
    rw [show q+2-2 = q by omega, show q+2-1 = q+1 by omega]
    nlinarith
  unfold mixSpan
  omega

/-- For a short separation both paths have the same depth. For a long
separation the later point uses one more division than the earlier one. -/
private theorem pair_sorted (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    {k : ℕ} (hw : WindowBound n p k D) (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    ‖p (k+mixSpan n+i) - p (k+mixSpan n+j)‖ ≤ (1-δ^(n/2))*D := by
  let h := (n-1)/2
  let m := n/2
  have hm : 1 ≤ m := by unfold m; omega
  have he : h = m ∨ h+1 = m := by unfold h m; omega
  have hd := (mix_power_bounds hn ha).2
  by_cases hg : j-i ≤ h
  · have hB : h*(n-1) < mixSpan n := (span_bounds hn).1
    let s := k+mixSpan n+i-1-h*(n-1)
    have hs : k ≤ s := by unfold s; omega
    have hx := common_mass hn ha hp hs h 0 (by omega) he
    have hy := common_mass hn ha hp hs h (j-i) hg he
    rw [show s+1+h*(n-1)+0 = k+mixSpan n+i by unfold s; omega] at hx
    rw [show s+1+h*(n-1)+(j-i) = k+mixSpan n+j by unfold s; omega] at hy
    exact pair_contraction hn ha.inside hp hw hd hx hy
  · have hB : (m-1)*n < mixSpan n := (span_bounds hn).2
    let s := k+mixSpan n+i-1-(m-1)*n
    have hs : k ≤ s := by unfold s; omega
    have ht : n-(j-i) ≤ m := by unfold h at hg; unfold m; omega
    have hx := common_mass hn ha hp hs (m-1) (m-1) le_rfl (Or.inr (show m-1+1 = m by omega))
    have hy := common_mass hn ha hp hs m (m-(n-(j-i))) (by omega) (Or.inl rfl)
    have h₁ : (m-1)*(n-1)+(m-1) = (m-1)*n := by
      rw [← Nat.mul_succ, show (n-1).succ = n by omega]
    have h₂ : m*(n-1) = (m-1)*(n-1)+(n-1) := by
      rw [← Nat.succ_mul, show (m-1).succ = m by omega]
    rw [show s+1+(m-1)*(n-1)+(m-1) = k+mixSpan n+i by unfold s; omega] at hx
    rw [show s+1+m*(n-1)+(m-(n-(j-i))) = k+mixSpan n+j by unfold s; omega] at hy
    exact pair_contraction hn ha.inside hp hw hd hx hy

/-- One block contracts the diameter, even when every division ratio differs. -/
theorem window_contraction (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    {k : ℕ} (hw : WindowBound n p k D) :
    WindowBound n p (k+mixSpan n) ((1-δ^(n/2))*D) := by
  intro i hi j hj
  rcases le_total i j with h | h
  · exact pair_sorted hn ha hp hw i j h hj
  · rw [norm_sub_rev]
    exact pair_sorted hn ha hp hw j i h hi

/-- The estimate applies to *all* pairs in the tail after m blocks. -/
theorem uniform_diameter (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    {k : ℕ} (hw : WindowBound n p k D) (m : ℕ) :
    ∀ i ≥ k+m*mixSpan n, ∀ j ≥ k+m*mixSpan n,
      ‖p i-p j‖ ≤ (1-δ^(n/2))^m * D := by
  apply window_tail hn ha.inside hp
  induction m with
  | zero => simpa using hw
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ' (1-δ^(n/2)) m, mul_assoc (1-δ^(n/2))]
    exact window_contraction hn ha hp ih

omit [NormedSpace ℝ E] in
theorem exists_window_bound (n : ℕ) (p : ℕ → E) (k : ℕ) :
    ∃ D, WindowBound n p k D := by
  let S := ∑ i ∈ range n, ‖p (k+i)‖
  have hs (i : ℕ) (hi : i < n) : ‖p (k+i)‖ ≤ S :=
    single_le_sum (f := fun j => ‖p (k+j)‖) (fun _ _ => norm_nonneg _) (mem_range.mpr hi)
  exact ⟨S+S, fun i hi j hj => (norm_sub_le _ _).trans (add_le_add (hs i hi) (hs j hj))⟩

/-- An estimate for every finite piece of the path. Each block of B=⌊(n−1)²/2⌋+1
edges costs at most B times the current diameter bound. -/
theorem uniform_partial_length (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    {k : ℕ} (hw : WindowBound n p k D) (t : ℕ) :
    (∑ i ∈ range t, ‖p (k+i) - p (k+i+1)‖) ≤
      (mixSpan n : ℝ) * D / δ^(n/2) := by
  let B := mixSpan n
  have hB : 0 < B := mixSpan_pos n
  have hd := mix_power_bounds hn ha
  induction t using Nat.strong_induction_on generalizing k D with
  | h t ih =>
    have ht := window_tail hn ha.inside hp hw
    have hc (u : ℕ) (hu : u ≤ B) :
        (∑ i ∈ range u, ‖p (k+i) - p (k+i+1)‖) ≤ (B : ℝ)*D := by
      calc
        _ ≤ ∑ _i ∈ range u, D := sum_le_sum (fun i _ => ht (k+i) (by omega) (k+i+1) (by omega))
        _ = (u : ℝ)*D := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (hw.nonneg hn)
    by_cases h : t ≤ B
    · apply (hc t h).trans
      rw [le_div_iff₀ hd.1]
      exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (hw.nonneg hn)) hd.2.le
    · have hr := ih (t-B) (by omega) (window_contraction hn ha hp hw)
      have hr' : (∑ i ∈ range (t-B), ‖p (k+(B+i)) - p (k+(B+i)+1)‖) ≤
          (B : ℝ) * ((1-δ^(n/2))*D) / δ^(n/2) := by
        simpa only [B, Nat.add_assoc] using hr
      rw [show t = B+(t-B) by omega, sum_range_add]
      apply (add_le_add (hc B le_rfl) hr').trans
      change (B : ℝ)*D + (B : ℝ)*((1-δ^(n/2))*D)/δ^(n/2) ≤ (B : ℝ)*D/δ^(n/2)
      apply le_of_eq
      have hne := hd.1.ne'
      field_simp
      ring

/-- The ordinary lengths of the edges of every tail are summable. -/
theorem uniform_finite_length (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    (k : ℕ) : Summable (fun i => ‖p (k+i) - p (k+i+1)‖) := by
  obtain ⟨D, hw⟩ := exists_window_bound n p k
  exact summable_of_sum_range_le (fun _ => norm_nonneg _) (uniform_partial_length hn ha hp hw)

/-- A quantitative upper bound using only the current window. -/
theorem uniform_length_bound (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    {k : ℕ} (hw : WindowBound n p k D) :
    (∑' i, ‖p (k+i) - p (k+i+1)‖) ≤ (mixSpan n : ℝ) * D / δ^(n/2) :=
  Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (uniform_partial_length hn ha hp hw)

/-- The remaining ordinary length decays at least geometrically by blocks. -/
theorem uniform_length_decay (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    {k : ℕ} (hw : WindowBound n p k D) (m : ℕ) :
    (∑' i, ‖p (k+m*mixSpan n+i) - p (k+m*mixSpan n+i+1)‖) ≤
      (mixSpan n : ℝ) * ((1-δ^(n/2))^m*D) / δ^(n/2) := by
  apply uniform_length_bound hn ha hp
  intro i _ j _
  exact uniform_diameter hn ha hp hw m _ (by omega) _ (by omega)

theorem uniform_cauchy (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p) :
    CauchySeq p := by
  apply cauchySeq_of_summable_dist
  simpa only [dist_eq_norm, zero_add] using uniform_finite_length hn ha hp 0

/-- In every complete real normed space, all uniformly interior walks converge. -/
theorem uniform_converges [CompleteSpace E] (hn : 2 ≤ n) (ha : UniformSplit a δ)
    (hp : Rule n a p) : ∃ L : E, Tendsto p atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (uniform_cauchy hn ha hp)

/-- The error is bounded geometrically from any starting window. -/
theorem uniform_error (hn : 2 ≤ n) (ha : UniformSplit a δ) (hp : Rule n a p)
    {k : ℕ} (hw : WindowBound n p k D) {L : E} (hL : Tendsto p atTop (𝓝 L))
    (m i : ℕ) (hi : k+m*mixSpan n ≤ i) :
    ‖p i-L‖ ≤ (1-δ^(n/2))^m * D := by
  apply le_of_tendsto ((tendsto_const_nhds.sub hL).norm)
  exact eventually_atTop.2 ⟨_, uniform_diameter hn ha hp hw m i hi⟩

/-- Equal consecutive vertices stay equal along the whole triangular array
formed by taking successive divisions within this run. -/
private theorem constant_cone (hp : Rule n a p) (s m : ℕ) (x : E)
    (hx : ∀ i ≤ m, p (s+i) = x) : p (s+m*n) = x := by
  induction m generalizing s with
  | zero => simpa using hx 0 le_rfl
  | succ m ih =>
    have hu := ih s (fun i hi => hx i (by omega))
    have hv := ih (s+1) (fun i hi => by
      rw [show s+1+i = s+(i+1) by omega]
      exact hx (i+1) (by omega))
    rw [Nat.succ_mul, ← Nat.add_assoc, hp (s+m*n), hu,
      show s+m*n+1 = s+1+m*n by omega, hv]
    module

/- The two surviving positions at the last pre-contraction time, also
used one step later. The order of the two positions depends on parity. -/
omit [NormedSpace ℝ E] in
private theorem paired_positions (hn : 2 ≤ n) (p : ℕ → E) (k : ℕ) :
    ‖p (k+(mixSpan n-1)) - p (k+(mixSpan n-1)+n/2)‖ =
    ‖p (k+(n-n/2-1)*n) - p (k+(n-n/2)+(n/2-1)*n)‖ := by
  let m := n/2
  have hm : 1 ≤ m := by unfold m; omega
  have hm' : m = n/2 := rfl
  have ht : ∃ t : ℕ, m = t+1 := ⟨m-1, by omega⟩
  rcases (show n = 2*m ∨ n = 2*m+1 by omega) with he | ho
  · have hb : mixSpan n-1 = (m-1)*n := by
      have h : (n-1)^2 = 2*((m-1)*n)+1 := by
        obtain ⟨t,ht⟩ := ht
        rw [he, ht, show 2*(t+1)-1 = 2*t+1 by omega, Nat.add_sub_cancel]
        ring
      unfold mixSpan; omega
    rw [show n-n/2 = m by omega, hb, ← hm',
      show k+(m-1)*n+m = k+m+(m-1)*n by omega]
  · have hb : mixSpan n-1 = (m+1)+(m-1)*n := by
      have h : (n-1)^2 = 2*((m+1)+(m-1)*n) := by
        obtain ⟨t,ht⟩ := ht
        rw [ho, ht, Nat.add_sub_cancel, Nat.add_sub_cancel]
        ring
      unfold mixSpan; omega
    have he : m*n = (m-1)*n+n := by
      rw [← Nat.succ_mul, show (m-1).succ = m by omega]
    rw [show n-n/2 = m+1 by omega, ← hm', Nat.add_sub_cancel,
      show k+(mixSpan n-1)+m = k+m*n by omega,
      show k+(mixSpan n-1) = k+(m+1)+(m-1)*n by omega, norm_sub_rev]

/-- At the last pre-contraction time two constant runs of lengths
⌈n/2⌉ and ⌊n/2⌋ still produce a pair separated by their full distance.
This is true for any sequence of ratios. -/
theorem two_runs (hn : 2 ≤ n) (hp : Rule n a p) {x y : E}
    (hx : ∀ i, 2*i < n → p i = x)
    (hy : ∀ i, n ≤ 2*i → i < n → p i = y) :
    ‖p (mixSpan n-1) - p (mixSpan n-1+n/2)‖ = ‖x-y‖ := by
  have h := paired_positions hn p 0
  have hu := constant_cone hp 0 (n-n/2-1) x (fun i hi => by
    rw [zero_add]; exact hx i (by omega))
  have hv := constant_cone hp (0+(n-n/2)) (n/2-1) y (fun i hi =>
    hy _ (by omega) (by omega))
  rw [hu, hv, zero_add] at h
  exact h

/-- A run of ones with its last entry reduced by δ loses exactly δ^(m+1)
at the tip of the triangular array when all ratios are δ. -/
private theorem cone_loss {q : ℕ → ℝ} (hp : Rule n (fun _ => δ) q) (s m : ℕ)
    (hx : ∀ i < m, q (s+i) = 1) (hy : q (s+m) = 1-δ) :
    q (s+m*n) = 1-δ^(m+1) := by
  induction m generalizing s with
  | zero => simpa using hy
  | succ m ih =>
    have hu := constant_cone hp s m 1 (fun i hi => hx i (by omega))
    have hv := ih (s+1) (fun i hi => by
      rw [show s+1+i = s+(i+1) by omega]
      exact hx (i+1) (by omega)) (by
      rw [show s+1+m = s+m.succ by omega]; exact hy)
    rw [Nat.succ_mul, ← Nat.add_assoc, hp (s+m*n), hu,
      show s+m*n+1 = s+1+m*n by omega, hv, smul_eq_mul, smul_eq_mul,
      pow_succ δ (m.succ)]
    change (1-δ)*1 + δ*(1-δ^(m+1)) = 1 - δ^(m+1)*δ
    ring

/-- Sharpness of the contraction factor for arbitrary seeds. Use the constant
ratio δ and the binary seed with zeros at positions 1,…,⌈n/2⌉, ones elsewhere. -/
theorem mixing_factor_optimal (hn : 2 ≤ n) (hδ : 0 < δ) (hu : δ ≤ 1/2)
    {q : ℕ → ℝ} (hp : Rule n (fun _ => δ) q)
    (h₀ : q 0 = 1)
    (hx : ∀ i, 1 ≤ i → i ≤ n-n/2 → q i = 0)
    (hy : ∀ i, n-n/2 < i → i < n → q i = 1) :
    WindowBound n q 0 1 ∧
    ‖q (mixSpan n) - q (mixSpan n+n/2)‖ = 1-δ^(n/2) := by
  constructor
  · have hq (i : ℕ) (hi : i < n) : q i = 0 ∨ q i = 1 := by
      by_cases h : i = 0
      · right; rw [h, h₀]
      by_cases h' : i ≤ n-n/2
      · left; exact hx _ (by omega) h'
      · right; exact hy _ (by omega) hi
    intro i hi j hj
    rw [zero_add, zero_add]
    rcases hq i hi with h | h <;> rcases hq j hj with g | g <;> rw [h, g] <;> norm_num
  · have hn' := mixSpan_pos n
    have hnq : q n = 1-δ := by
      have h := hp 0
      rw [zero_add, h₀, hx (0+1) (by omega) (by omega), smul_eq_mul, smul_eq_mul] at h
      simpa using h
    have h := paired_positions hn q 1
    have hx' := constant_cone hp 1 (n-n/2-1) 0 (fun i hi => hx _ (by omega) (by omega))
    have hy' := cone_loss hp (1+(n-n/2)) (n/2-1)
      (fun i hi => hy _ (by omega) (by omega))
      (by rw [show 1+(n-n/2)+(n/2-1) = n by omega, hnq])
    have ha : UniformSplit (fun _ => δ) δ :=
      ⟨hδ, fun _ => ⟨le_rfl, by linarith only [hu]⟩⟩
    rw [show n/2-1+1 = n/2 by omega] at hy'
    rw [hx', hy', show 1+(mixSpan n-1) = mixSpan n by omega, zero_sub, norm_neg,
      Real.norm_of_nonneg (sub_nonneg.mpr (mix_power_bounds hn ha).2.le)] at h
    exact h

/-- The lag is optimal for a uniform strict diameter bound over arbitrary
seeds. A binary seed witnesses failure of every smaller lag, even at ratio 1/2. -/
theorem mixing_span_optimal (hn : 2 ≤ n) :
    ∃ p : ℕ → ℝ, Rule n (fun _ => (1/2 : ℝ)) p ∧ WindowBound n p 0 1 ∧
      ∀ b < mixSpan n, ∀ D : ℝ, D < 1 → ¬ WindowBound n p b D := by
  let v (i : ℕ) : ℝ := if 2*i < n then 0 else 1
  let p := Midpoint.walk n hn v
  have hp : Rule n (fun _ => (1/2 : ℝ)) p := by
    intro k
    unfold p
    rw [Midpoint.walk_follows hn v k]
    module
  have hx (i : ℕ) (h : 2*i < n) : p i = 0 := by
    rw [show p i = v i from Midpoint.walk_initial hn v (by omega)]
    exact if_pos h
  have hy (i : ℕ) (h : n ≤ 2*i) (hi : i < n) : p i = 1 := by
    rw [show p i = v i from Midpoint.walk_initial hn v hi]
    exact if_neg (not_lt.mpr h)
  refine ⟨p, hp, ?_, ?_⟩
  · intro i hi j hj
    rw [zero_add, zero_add, show p i = v i from Midpoint.walk_initial hn v hi,
      show p j = v j from Midpoint.walk_initial hn v hj]
    unfold v
    split_ifs <;> norm_num
  · intro b hb D hD hw
    have ha : Inside (fun _ => (1/2 : ℝ)) := by intro k; norm_num
    have h := window_tail hn ha hp hw (mixSpan n-1) (by omega)
      (mixSpan n-1+n/2) (by omega)
    rw [two_runs hn hp hx hy] at h
    norm_num at h
    exact (not_lt.mpr h) hD

end Spiral
end
