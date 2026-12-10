module

public import VibeMath.Lower

/-!
# The five-line estimate for a thin triangle
The weights give a quadratic in the separator slope on each of three intervals.
Here r is the reciprocal of the left slope of the rescaled tent.
-/

@[expose] public section

namespace VibeMath
noncomputable section

def firstW (r p : ℝ) : ℝ :=
  (4 * p ^ 2 + 4 * p + 5 + r * (4 * p ^ 2 + 12 * p + 1) + 4 * r ^ 2 * p ^ 2) / 8

def middleW (r p : ℝ) : ℝ := firstW r p + (2 * p - 1) * (1 - r / 2)

def lastW (r p : ℝ) : ℝ := middleW r p + (p - 1) * (p - 1 / 2 + r / 2)

def thresholdW (r p : ℝ) : ℝ := (1 + r) * (p + 1 / 2) ^ 2 * (1 / 2 + d)

def leadCoeff (r : ℝ) : ℝ := (1 + r + r ^ 2) / 2 - (1 + r) * (1 / 2 + d)

def tailSlope (r : ℝ) : ℝ := 2 * (leadCoeff r + 1) + 1 + r - (1 + r) * (1 / 2 + d)

def tentRatio (r : ℝ) : Prop := r = 2 * Real.sqrt 2 - 2 ∨ r = (1 + Real.sqrt 2) / 2

lemma coefficient_bounds {r : ℝ} (hr : tentRatio r) :
    0 < r ∧ r ≤ 2 ∧ 0 ≤ leadCoeff r + 1 ∧ leadCoeff r ≤ 0 ∧ 0 ≤ tailSlope r ∧
    thresholdW r 0 ≤ firstW r 0 ∧ thresholdW r (1 / 2) ≤ firstW r (1 / 2) ∧
    thresholdW r 1 ≤ middleW r 1 := by
  rcases hr with rfl | rfl <;>
    unfold tailSlope leadCoeff thresholdW middleW firstW d <;>
    repeat' constructor
  all_goals nlinarith only [radical, radical_bounds.1, radical_bounds.2]

lemma shallow_bound (p : ℝ) (hp : p ≤ 1 / 4) : 2 / (3 - 2 * p) ≤ cutoff := by
  unfold cutoff
  have := d_pos
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith [d_bounds.2]

/-- Interpolate the endpoint gaps and retain the nonnegative quadratic remainder. -/
theorem five_line_bound {r p : ℝ} (hr : tentRatio r) (hp : 1 / 4 ≤ p) :
    thresholdW r p ≤ if p ≤ 1 / 2 then firstW r p else
      if p ≤ 1 then middleW r p else lastW r p := by
  obtain ⟨_, _, ht, hc, hs, h₀, h₁, h₂⟩ := coefficient_bounds hr
  split
  · rename_i hlo
    have h := mul_nonneg_of_nonpos_of_nonpos hc
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p by linarith) (sub_nonpos.mpr hlo))
    have h0 := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1 - 2 * p by linarith)
    have h1 := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * p by linarith)
    unfold leadCoeff firstW thresholdW at *
    linarith only [h, h0, h1]
  · rename_i hlo
    split
    · rename_i hhi
      have h := mul_nonneg_of_nonpos_of_nonpos hc
        (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p - 1 / 2 by linarith) (sub_nonpos.mpr hhi))
      have h1 := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 - 2 * p by linarith)
      have h2 := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * p - 1 by linarith)
      unfold leadCoeff middleW firstW thresholdW at *
      linarith only [h, h1, h2]
    · rename_i hhi
      have h := mul_nonneg ht (sq_nonneg (p - 1))
      have h' := mul_nonneg hs (show 0 ≤ p - 1 by linarith)
      unfold tailSlope leadCoeff lastW middleW firstW thresholdW at *
      linarith only [h, h', h₂]

/-- Complete the square after integrating each affine bound on its assigned interval. -/
lemma integrated_bound (B W L area scale : ℝ) (hs : 0 < scale) (hw : 0 < W)
    (harea : area ≤ L * B - L ^ 2 * W)
    (hW : scale * B ^ 2 * (1 / 2 + d) ≤ W) :
    4 * scale * area ≤ cutoff := by
  have hd := d_pos
  unfold cutoff
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hw
  have h : 4 * area * W ≤ B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right harea hw.le, sq_nonneg (2 * L * W - B)]
  linarith [mul_le_mul_of_nonneg_left h
    (show 0 ≤ scale * (1 + 2 * d) by positivity)]

/-- The abstract contradiction in the existential target, with geometry kept explicit
as two hypotheses. -/
theorem no_worst_of_bounds {T : Type*} {P : T → Type*} (coverage : {t : T} → P t → ℝ)
    (strict : ∀ t, ∃ q : P t, cutoff < coverage q)
    (thin : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ q : P t, coverage q ≤ cutoff + ε) :
    ¬ ∃ (best : (t : T) → P t) (worst : T),
      (∀ (t : T) (q : P t), coverage q ≤ coverage (best t)) ∧
      (∀ t : T, coverage (best worst) ≤ coverage (best t)) := by
  rintro ⟨best, worst, hbest, hworst⟩
  obtain ⟨q, hq⟩ := strict worst
  obtain ⟨t, ht⟩ := thin ((coverage q - cutoff) / 2) (by linarith)
  linarith [hbest worst q, hworst t, ht (best t)]

end
end VibeMath
