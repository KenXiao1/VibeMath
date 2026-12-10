module

public import Mathlib

/-!
Scalar inequalities used in the sharp lower bound for MO 352563.
The geometric realizations of the three scores are in the research note.
-/

@[expose] public section

namespace VibeMath
noncomputable section

def d : ℝ := (1 + 2 * Real.sqrt 2) / 7
def cutoff : ℝ := 2 / (1 + 2 * d)

lemma radical : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma radical_bounds : 14142 / 10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 := by
  constructor <;> nlinarith [radical, Real.sqrt_nonneg 2]

lemma d_bounds : 5469 / 10000 < d ∧ d < 547 / 1000 := by
  unfold d
  constructor <;> linarith [radical_bounds.1, radical_bounds.2]

lemma d_pos : 0 < d := by linarith [d_bounds.1]

lemma d_equation : 7 * d ^ 2 - 2 * d - 1 = 0 := by
  unfold d
  linear_combination (4 / 7) * radical

lemma cutoff_value : cutoff = (18 - 8 * Real.sqrt 2) / 7 := by
  unfold cutoff d
  field_simp
  nlinarith [radical]

/-- The polynomial comparison on the part of shape space next to the thin limit. -/
lemma small_side (b : ℝ) (lo : d < b) (hi : b ≤ 3 / 5) :
    (1 + b) ^ 4 < 16 * d ^ 2 * (b * (2 * d + 2 * b)) := by
  let u := b - d
  have hu : 0 < u := sub_pos.mpr lo
  have huv : u ≤ 3 / 50 := by unfold u; linarith [d_bounds.1]
  have hd := d_pos
  have hbound :
      u ^ 3 + (4 * d + 4) * u ^ 2 + (32 * d / 7 + 16 / 7) * u ≤
      (3 / 50 : ℝ) ^ 3 + (4 * (547 / 1000) + 4) * (3 / 50) ^ 2 +
        (32 * (547 / 1000) / 7 + 16 / 7) * (3 / 50) := by
    have := d_bounds.2.le
    gcongr
  have hpos :
      0 < 256 * d / 49 - 96 / 49 - (u ^ 3 + (4 * d + 4) * u ^ 2 + (32 * d / 7 + 16 / 7) * u) := by
    linarith [d_bounds.1]
  have h := mul_pos hu hpos
  have hb : b = d + u := by unfold u; ring
  rw [hb]
  linear_combination h -
    (9 * d ^ 2 + d * (92 * u / 7 + 2) + 26 * u ^ 2 / 7 + 100 * u / 49 + 1) * d_equation

/-- A secant plus a positive correction proves the large-side estimate. -/
lemma large_side (b : ℝ) (lo : 3 / 5 ≤ b) (hi : b ≤ 17 / 20) :
    21 * (1 + b) ^ 4 < 100 * (b * (1 + 2 * b + 7 / 25 * b ^ 2)) := by
  have hb : 0 < b := by linarith
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo))
    (show 0 ≤ (8400 * b ^ 2 + 34580 * b + 16257) / 400 by positivity)
  linarith

lemma comparison (a b : ℝ) (ha : 0 < a) (hb : d < b)
    (hgap : 2 * d - 1 ≤ b ^ 2 - a ^ 2) (hshort : a * (4 * d - 1) ≤ b)
    (hlong : b * (4 * d - 1) ≤ 1) :
    (1 + b) ^ 4 < 16 * d ^ 2 * (b * ((1 + b) ^ 2 - a ^ 2)) := by
  have hd := d_pos
  have hb0 : 0 < b := lt_trans hd hb
  by_cases h : b ≤ 3 / 5
  · apply lt_of_lt_of_le (small_side b hb h)
    have : 2 * d + 2 * b ≤ (1 + b) ^ 2 - a ^ 2 := by linarith
    gcongr
  · have hb' : b ≤ 17 / 20 := by nlinarith [d_bounds.1]
    have hratio : 1187 / 1000 * a ≤ b := by nlinarith [d_bounds.1]
    have ha2 : a ^ 2 ≤ 18 / 25 * b ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by positivity) hratio 2, sq_nonneg a]
    have h1 : 1 + 2 * b + 7 / 25 * b ^ 2 ≤ (1 + b) ^ 2 - a ^ 2 := by linarith
    have h2 : 100 / 21 ≤ 16 * d ^ 2 := by nlinarith [d_bounds.1]
    calc
      (1 + b) ^ 4 < 100 / 21 * (b * (1 + 2 * b + 7 / 25 * b ^ 2)) := by
        linarith [large_side b (le_of_not_ge h) hb']
      _ ≤ _ := by gcongr

/-- A triangle with side lengths a,b,1, normalized apex (x,h), and
z = b * (2 cos (angle / 2)) / (1 + b) ^ 2. At least one score strictly beats the limit. -/
theorem strict_lower (a b x h z : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hx : x ≤ 1 / 2) (hh : 0 < h) (hA : a ^ 2 = x ^ 2 + h ^ 2)
    (hB : b ^ 2 = (1 - x) ^ 2 + h ^ 2) (hz : 0 ≤ z)
    (hz2 : z ^ 2 * (1 + b) ^ 4 = b * ((1 + b) ^ 2 - a ^ 2)) :
    cutoff < 2 / (3 - 2 * x) ∨ cutoff < 4 * b / (3 * b + 1) ∨
    cutoff < 4 * a / (3 * a + b) ∨ cutoff < 4 * z / (1 + 2 * z) := by
  have hd := d_pos
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hx' : 0 < 3 - 2 * x := by linarith
  unfold cutoff
  by_contra! hle
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hle
  rw [div_le_div_iff₀ hx' (by positivity)] at h₁
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h₂ h₃ h₄
  have hbd : d < b := by
    have hu : 1 - x < b := by nlinarith [sq_pos_of_pos hh]
    linarith
  have hc := comparison a b ha hbd (by linarith) (by linarith) (by linarith)
  rw [← hz2] at hc
  have hz' : 4 * d * z ≤ 1 := by linarith
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz' 2)
    (show 0 ≤ (1 + b) ^ 4 by positivity)
  linarith

end
end VibeMath
