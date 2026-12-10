module

public import VibeMath.Upper

/-!
# The reflected overlap of a triangle
At relative height v the interval of the triangle has length 1-v and doubled
midpoint 1-Xv. Integrating the overlap with its reflection gives Section 2.1.
-/

@[expose] public section

namespace VibeMath
noncomputable section
open Set MeasureTheory

def overlap (X c v : ℝ) : ℝ := max 0 (1 - v - |1 - c - X * v|)

lemma affine_integral (m c a b : ℝ) :
    (∫ v in a..b, m * v + c) = m * ((b ^ 2 - a ^ 2) / 2) + (b - a) * c := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]

lemma reflected_identity {X c : ℝ} (hX : 0 < X) (h1 : X ≤ 1)
    (hlo : 1 - X ≤ c) (hhi : c ≤ 1) :
    2 / (2 + X) - 2 * (∫ v in (0 : ℝ)..1, overlap X c v) =
    (X * c + 2 * c - 2) ^ 2 / (X * (X + 1) * (X + 2)) := by
  let s := (1 - c) / X
  let t := (2 - c) / (1 + X)
  have hs : 0 ≤ s := div_nonneg (by linarith) hX.le
  have ht : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hst : s ≤ t := by
    unfold s t
    rw [div_le_div_iff₀ hX (by positivity)]
    linarith
  have hi (a b : ℝ) : IntervalIntegrable (overlap X c) volume a b :=
    Continuous.intervalIntegrable (by unfold overlap; fun_prop) _ _
  have hleft : (∫ v in (0 : ℝ)..s, overlap X c v) = ∫ v in (0 : ℝ)..s, (X - 1) * v + c := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro v hv
    have hvs := (le_div_iff₀ hX).mp hv.2
    have hwidth := mul_le_mul_of_nonneg_left (hv.2.trans (hst.trans ht)) (sub_nonneg.mpr h1)
    unfold overlap
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - c - X * v), max_eq_right (by linarith)]
    ring
  have hmiddle : (∫ v in s..t, overlap X c v) = ∫ v in s..t, -(1 + X) * v + (2 - c) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro v hv
    have hvs := (div_le_iff₀ hX).mp hv.1
    have hvt := (le_div_iff₀ (by positivity : 0 < 1 + X)).mp hv.2
    unfold overlap
    rw [abs_of_nonpos (by linarith : 1 - c - X * v ≤ 0), max_eq_right (by linarith)]
    ring
  have hright : (∫ v in t..(1 : ℝ), overlap X c v) = 0 := by
    calc
      _ = ∫ _v in t..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht]
        intro v hv
        have hvt := (div_le_iff₀ (by positivity : 0 < 1 + X)).mp hv.1
        unfold overlap
        exact max_eq_left (by linarith [neg_le_abs (1 - c - X * v)])
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t),
    hleft, hmiddle, hright, affine_integral, affine_integral]
  unfold s t
  field_simp
  ring

theorem reflection_bound {X : ℝ} (hX : 0 < X) (h1 : X ≤ 1) (c : ℝ) :
    2 * (∫ v in (0 : ℝ)..1, overlap X c v) ≤ 2 / (2 + X) := by
  let k := min 1 (max (1 - X) c)
  have hlo : 1 - X ≤ k := le_min (by linarith) (le_max_left _ _)
  have hhi : k ≤ 1 := min_le_left _ _
  have hclamp : (∫ v in (0 : ℝ)..1, overlap X c v) ≤ ∫ v in (0 : ℝ)..1, overlap X k v := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by unfold overlap; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold overlap; fun_prop) _ _)
    intro v hv
    have hv0 := mul_nonneg hX.le hv.1
    have hv1 := mul_le_mul_of_nonneg_left hv.2 hX.le
    apply max_le_max le_rfl
    apply sub_le_sub_left
    have hpos := le_abs_self (1 - c - X * v)
    have hneg := neg_le_abs (1 - c - X * v)
    apply abs_le.mpr
    unfold k
    constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
  have hs := reflected_identity hX h1 hlo hhi
  have hn : 0 ≤ (X * k + 2 * k - 2) ^ 2 / (X * (X + 1) * (X + 2)) := by positivity
  linarith

end
end VibeMath
