module

public import VibeMath.Upper

/-!
# Integrated thin-triangle bound
Every integrable fiber profile satisfying the five affine bounds in Section 4.2
has normalized coverage at most the proposed cutoff.
-/

@[expose] public section

namespace VibeMath
noncomputable section
open MeasureTheory Set

/-- Upper bound on a fiber length, with an assigned interval width. -/
structure Strip (f : ℝ → ℝ) (x y : ℝ) where
  m : ℝ
  c : ℝ
  w : ℝ
  nonneg : 0 ≤ w
  dominates : ∀ t ∈ Icc x y, f t ≤ m * t + c

variable {f : ℝ → ℝ} {x y : ℝ}

def Strip.cost (s : Strip f x y) (a : ℝ) : ℝ :=
  s.w * (s.m * (a + s.w / 2) + s.c)

lemma Strip.estimate (s : Strip f x y) (hf : ∀ a b, IntervalIntegrable f volume a b)
    {a : ℝ} (hx : x ≤ a) (hy : a + s.w ≤ y) :
    (∫ t in a..a + s.w, f t) ≤ s.cost a := by
  have hab := le_add_of_nonneg_right (a := a) s.nonneg
  calc
    _ ≤ ∫ t in a..a + s.w, s.m * t + s.c :=
      intervalIntegral.integral_mono_on hab (hf _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht =>
          s.dominates t ⟨hx.trans ht.1, ht.2.trans hy⟩
    _ = _ := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
        smul_eq_mul]
      unfold Strip.cost
      ring

def totalCost (a b c d e : Strip f x y) : ℝ :=
  a.cost x + b.cost (x + a.w) + c.cost (x + a.w + b.w) +
  d.cost (x + a.w + b.w + c.w) + e.cost (x + a.w + b.w + c.w + d.w)

lemma sum_estimates (a b c d e : Strip f x y) (hf : ∀ u v, IntervalIntegrable f volume u v)
    (he : x + a.w + b.w + c.w + d.w + e.w = y) :
    (∫ t in x..y, f t) ≤ totalCost a b c d e := by
  have ha := a.nonneg
  have hb := b.nonneg
  have hc := c.nonneg
  have hd := d.nonneg
  have he' := e.nonneg
  have h1 := a.estimate hf le_rfl (by linarith)
  have h2 := b.estimate hf (a := x + a.w) (by linarith) (by linarith)
  have h3 := c.estimate hf (a := x + a.w + b.w) (by linarith) (by linarith)
  have h4 := d.estimate hf (a := x + a.w + b.w + c.w) (by linarith) (by linarith)
  have h5 := e.estimate hf (a := x + a.w + b.w + c.w + d.w) (by linarith) he.le
  have h := add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
  simp only [intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _), he] at h
  exact h

/-- The five inequalities in the fiber table apply for any signed horizontal shift. -/
structure Roof (f : ℝ → ℝ) (x y r p a b : ℝ) : Prop where
  left : ∀ t ∈ Icc x y, f t ≤ (1 / r + p) * t + -b
  base : ∀ t ∈ Icc x y, f t ≤ 1 / r * t + -(a / r)
  right : ∀ t ∈ Icc x y, f t ≤ (p - 1) * t + (1 - b)
  line : ∀ t ∈ Icc x y, f t ≤ -p * t + (b + p * a)
  endSide : ∀ t ∈ Icc x y, f t ≤ -1 * t + 1

set_option maxHeartbeats 1600000 in
-- The four orders each expand five affine integrals and clear their denominators.
theorem fiber_bound {r p a b : ℝ} (hr : tentRatio r) (hp : 0 ≤ p) (hxy : x ≤ y)
    (hf : ∀ u v, IntervalIntegrable f volume u v) (H : Roof f x y r p a b) :
    4 * (1 + r) * (∫ t in x..y, f t) ≤ cutoff := by
  have hr0 := (coefficient_bounds hr).1
  have hr2 := (coefficient_bounds hr).2.1
  have hr1 : 1 / 2 < r := by
    rcases hr with rfl | rfl <;> linarith [radical_bounds.1]
  have hd := d_pos
  by_cases hsmall : p ≤ 1 / 4
  · let z := (1 - p) * r / (1 + r)
    let B := (1 - p) / (1 + r) + p
    let W := (1 + r) * B ^ 2 * ((3 - 2 * p) / 2)
    let L := (y - x) / (2 + p * r)
    have hl : 0 ≤ L := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
    have h1 : 0 ≤ 1 - p := by linarith
    have hz : 0 ≤ z := by unfold z; positivity
    have hz1 : 0 ≤ 1 - z := by
      unfold z
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    have hB : 0 < B := by
      have : 0 < 1 - p := by linarith
      unfold B
      positivity
    have hW : 0 < W := by
      have : 0 < 3 - 2 * p := by linarith
      unfold W
      positivity
    let u : Strip f x y := ⟨_, _, L * z, by positivity, H.left⟩
    let v : Strip f x y := ⟨_, _, L * (p * r), by positivity, H.base⟩
    let w : Strip f x y := ⟨_, _, L * (1 - z), by positivity, H.right⟩
    let j : Strip f x y := ⟨_, _, L, hl, H.line⟩
    let k : Strip f x y := ⟨_, _, 0, le_rfl, H.endSide⟩
    apply integrated_bound B W L _ _ (by positivity) hW
    · apply le_trans (sum_estimates u v j w k hf ?_) (le_of_eq ?_)
      · dsimp [u, v, j, w, k, L]
        field_simp
        ring
      · dsimp [totalCost, Strip.cost, u, v, j, w, k, W, B, z]
        field_simp
        ring
    · exact mul_le_mul_of_nonneg_left (by linarith [d_bounds.2]) (by positivity)
  · have hp' : 1 / 4 ≤ p := le_of_not_ge hsmall
    let z := r / 2
    let e := p + (r - 1) / 2
    let B := p + 1 / 2
    let L := (y - x) / (2 + p * r + e)
    have he : 0 ≤ e := by unfold e; linarith
    have hl : 0 ≤ L := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
    have hz : 0 ≤ z := by unfold z; positivity
    have hz1 : 0 ≤ 1 - z := by unfold z; linarith
    let u : Strip f x y := ⟨_, _, L * z, by positivity, H.left⟩
    let v : Strip f x y := ⟨_, _, L * (p * r), by positivity, H.base⟩
    let w : Strip f x y := ⟨_, _, L * (1 - z), by positivity, H.right⟩
    let j : Strip f x y := ⟨_, _, L, hl, H.line⟩
    let k : Strip f x y := ⟨_, _, L * e, by positivity, H.endSide⟩
    have gap := five_line_bound hr hp'
    have hpos : 0 < thresholdW r p := by unfold thresholdW; positivity
    split at gap
    · apply integrated_bound B _ L _ _ (by positivity) (lt_of_lt_of_le hpos gap) _ gap
      apply le_trans (sum_estimates u v j w k hf ?_) (le_of_eq ?_)
      · dsimp [u, v, j, w, k, L]
        field_simp
        ring
      · dsimp [totalCost, Strip.cost, u, v, j, w, k, firstW, B, z, e]
        field_simp
        ring
    · split at gap
      · apply integrated_bound B _ L _ _ (by positivity) (lt_of_lt_of_le hpos gap) _ gap
        apply le_trans (sum_estimates u v w j k hf ?_) (le_of_eq ?_)
        · dsimp [u, v, j, w, k, L]
          field_simp
          ring
        · dsimp [totalCost, Strip.cost, u, v, j, w, k, middleW, firstW, B, z, e]
          field_simp
          ring
      · apply integrated_bound B _ L _ _ (by positivity) (lt_of_lt_of_le hpos gap) _ gap
        apply le_trans (sum_estimates u v w k j hf ?_) (le_of_eq ?_)
        · dsimp [u, v, j, w, k, L]
          field_simp
          ring
        · dsimp [totalCost, Strip.cost, u, v, j, w, k, lastW, middleW, firstW, B, z, e]
          field_simp
          ring

end
end VibeMath
