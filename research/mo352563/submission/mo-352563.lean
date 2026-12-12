import OMAStatements.S_mo_352563

/-!
# An optimal packing for every triangle and the unattained infimum

The statement in MathOverflow 352563 asks for a best packing in every triangle
and a triangle where the best coverage is smallest. The first request is
possible, the second impossible. See `VibeMath.solution` for both conclusions.

* `VibeMath.MixedArea.maximizingPair` constructs an optimizer by a finite search
  over directions and weights. It uses support functions, Brunn–Minkowski,
  seven face systems and polynomial sign projection on twelve closed charts.
  The output consists of two convex hulls with coordinates algebraic over the
  input field. `VibeMath.optimal_hulls` compares the sum of the two areas with
  every pair of congruent convex regions, including nonclosed competitors.
* The sharp infimum is (18 - 8 sqrt 2) / 7. Reflection, glide reflection or a
  rotation through half a vertex angle gives strictly more for each triangle.
  A family of thin triangles approaches this bound.

The final theorem refutes the exact upstream conjunction using both results.
-/

-- From VibeMath/Lower.lean

/-!
Scalar inequalities used in the sharp lower bound for MO 352563.
The geometric realizations of the three scores are in the research note.
-/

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

-- From VibeMath/Upper.lean

/-!
# The five-line estimate for a thin triangle
The weights give a quadratic in the separator slope on each of three intervals.
Here r is the reciprocal of the left slope of the rescaled tent.
-/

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

-- From VibeMath/Reflection.lean

/-!
# The reflected overlap of a triangle
At relative height v the interval of the triangle has length 1-v and doubled
midpoint 1-Xv. Integrating the overlap with its reflection gives Section 2.1.
-/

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

-- From VibeMath/Fibers.lean

/-!
# Integrated thin-triangle bound
Every integrable fiber profile satisfying the five affine bounds in Section 4.2
has normalized coverage at most the proposed cutoff.
-/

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

-- From VibeMath/Packing.lean

/-!
Area and separation for the exact MathOverflow packing definition.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {T : Triangle}

lemma motion_area (g : Plane ≃ᵢ Plane) (s : Set Plane) :
    volume.real (g '' s) = volume.real s := by
  unfold Measure.real
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    g.isometry.euclideanHausdorffMeasure_image]

lemma mate_convex (p : Packing T) : Convex ℝ (p.motion '' p.piece) :=
  p.convex_piece.affine_image p.motion.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap

lemma mate_interior (p : Packing T) : (interior (p.motion '' p.piece)).Nonempty := by
  change (interior (p.motion.toHomeomorph '' p.piece)).Nonempty
  rw [← p.motion.toHomeomorph.image_interior p.piece]
  exact p.hasInterior.image _

lemma packing_ae_disjoint (p : Packing T) :
    AEDisjoint volume p.piece (p.motion '' p.piece) :=
  p.separate.aedisjoint.congr
    (interior_ae_eq_of_null_frontier (p.convex_piece.addHaar_frontier volume)).symm
    (interior_ae_eq_of_null_frontier ((mate_convex p).addHaar_frontier volume)).symm

/-- The common boundary costs no area, even if it contains a segment. -/
theorem coverage_eq (p : Packing T) :
    coverage p = 2 * volume.real p.piece / volume.real T.closedInterior := by
  change volume.real (p.piece ∪ p.motion '' p.piece) / _ = _
  rw [measureReal_union₀ ((mate_convex p).nullMeasurableSet volume) (packing_ae_disjoint p)
    p.compact_piece.measure_lt_top.ne
    (p.compact_piece.image p.motion.continuous).measure_lt_top.ne,
    motion_area, two_mul]
  rfl

/-- Separation for the two full closed pieces, including their boundary points. -/
theorem packing_separator (p : Packing T) :
    ∃ (f : StrongDual ℝ Plane) (b : ℝ), f ≠ 0 ∧
      (∀ x ∈ p.piece, f x ≤ b) ∧ ∀ x ∈ p.piece, b ≤ f (p.motion x) := by
  have hc := mate_convex p
  have hn := mate_interior p
  obtain ⟨f, b, hf, h₁, h₂⟩ := geometric_hahn_banach_of_nonempty_interior
    p.convex_piece hc.interior p.separate p.hasInterior hn
  refine ⟨f, b, hf, h₁, fun x hx ↦ ?_⟩
  have h : closure (interior (p.motion '' p.piece)) ⊆ {y | b ≤ f y} :=
    closure_minimal h₂ (isClosed_le continuous_const f.continuous)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hn] at h
  exact h (subset_closure (mem_image_of_mem p.motion hx))

end
end VibeMath

-- From VibeMath/Sections.lean

/-!
Fubini's theorem for compact pieces in product coordinates.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

abbrev XY := ℝ × ℝ

def sectionAt (s : Set XY) (x : ℝ) := {y : ℝ | (x, y) ∈ s}

def lengthAt (s : Set XY) (x : ℝ) := volume.real (sectionAt s x)

variable {s : Set XY}

lemma compact_section (hs : IsCompact s) (x : ℝ) : IsCompact (sectionAt s x) := by
  apply (hs.image continuous_snd).of_isClosed_subset
  · exact hs.isClosed.preimage (continuous_const.prodMk continuous_id)
  · exact fun y hy ↦ ⟨(x, y), hy, rfl⟩

lemma section_integral (hs : IsCompact s) :
    Integrable (lengthAt s) ∧ volume.real s = ∫ x, lengthAt s x := by
  have hi : Integrable (s.indicator (1 : XY → ℝ)) (volume.prod volume) := by
    apply (integrable_indicator_iff hs.measurableSet).mpr
    exact integrableOn_const (μ := volume) hs.measure_lt_top.ne
  have he : lengthAt s = fun x ↦ ∫ y : ℝ, s.indicator (1 : XY → ℝ) (x, y) := by
    funext x
    unfold lengthAt
    rw [← integral_indicator_one (compact_section hs x).measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : (x, y) ∈ s <;> simp [sectionAt, h]
  rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_prod _ hi, integral_indicator_one hs.measurableSet]
  rfl

lemma section_interval {a b : ℝ} (hs : IsCompact s) (hab : a ≤ b)
    (h : ∀ u ∈ s, u.1 ∈ Icc a b) :
    volume.real s = ∫ x in a..b, lengthAt s x := by
  rw [(section_integral hs).2, intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have he : sectionAt s x = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hx (h (x, y) hy)
  simp [lengthAt, he]

lemma section_projection (hs : IsCompact s) (hc : Convex ℝ s) (hne : s.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.fst '' s = Icc a b := by
  have hi := hs.image continuous_fst
  have hn := hne.image (@Prod.fst ℝ ℝ)
  obtain ⟨a, ha⟩ := hi.exists_isLeast hn
  obtain ⟨b, hb⟩ := hi.exists_isGreatest hn
  refine ⟨a, b, ha.2 hb.1, Subset.antisymm (fun x hx ↦ ⟨ha.2 hx, hb.2 hx⟩) ?_⟩
  exact (hc.isPreconnected.image _ continuous_fst.continuousOn).Icc_subset ha.1 hb.1

lemma length_le_of_diff (hs : IsCompact s) {x c : ℝ} (hx : x ∈ Prod.fst '' s)
    (hd : ∀ y ∈ sectionAt s x, ∀ z ∈ sectionAt s x, y - z ≤ c) : lengthAt s x ≤ c := by
  obtain ⟨⟨x, t⟩, ht, rfl⟩ := hx
  obtain ⟨u, hu⟩ := (compact_section hs x).exists_isLeast ⟨t, ht⟩
  have hc : 0 ≤ c := by simpa using hd u hu.1 u hu.1
  have sub : sectionAt s x ⊆ Icc u (u + c) := fun y hy ↦
    ⟨hu.2 hy, by linarith [hd y hy u hu.1]⟩
  apply (measureReal_mono sub isCompact_Icc.measure_lt_top.ne).trans_eq
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Tent with left slope 1/r and right slope -1. -/
def inTent (r x y : ℝ) : Prop := 0 ≤ y ∧ y ≤ 1 / r * x ∧ y ≤ 1 - x

/-- The vertical coordinates of the lower piece may depend on x and reverse
orientation. Only preservation of distances along the fibers is used. -/
theorem translated_sections_bound {r p a b D : ℝ} (hr : tentRatio r) (hp : 0 ≤ p) (hD : 0 < D)
    (hs : IsCompact s) (hc : Convex ℝ s) (hne : s.Nonempty)
    (v : ℝ → ℝ → ℝ)
    (hv : ∀ x y z, |v x y - v x z| = |y - z|)
    (h : ∀ x y, (x, y) ∈ s → inTent r x (D * y) ∧ b - p * x ≤ D * y ∧
      inTent r (x - a) (D * v x y) ∧ D * v x y ≤ b - p * (x - a)) :
    4 * (1 + r) * (D * volume.real s) ≤ cutoff := by
  obtain ⟨l, u, hlu, he⟩ := section_projection hs hc hne
  rw [section_interval hs hlu (fun a ha ↦ he ▸ mem_image_of_mem Prod.fst ha)]
  rw [← intervalIntegral.integral_const_mul]
  apply fiber_bound (a := a) (b := b) hr hp hlu
    (fun _ _ ↦ ((section_integral hs).1.const_mul D).intervalIntegrable)
  have bound (x : ℝ) (hx : x ∈ Icc l u) {c : ℝ}
      (H : ∀ y z : ℝ, (x, y) ∈ s → (x, z) ∈ s → D * y - D * z ≤ c) : D * lengthAt s x ≤ c := by
    rw [mul_comm, ← le_div_iff₀ hD]
    apply length_le_of_diff hs (he.symm ▸ hx)
    intro y hy z hz
    rw [le_div_iff₀ hD]
    linarith [H y z hy hz]
  have other (x : ℝ) (hx : x ∈ Icc l u) {c : ℝ}
      (H : ∀ y z : ℝ, (x, y) ∈ s → (x, z) ∈ s → D * v x y - D * v x z ≤ c) :
      D * lengthAt s x ≤ c := by
    apply bound x hx
    intro y z hy hz
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) hD.le).trans
    rw [← hv, ← abs_of_pos hD, ← abs_mul, mul_sub]
    exact abs_le.mpr ⟨by linarith [H z y hz hy], H y z hy hz⟩
  constructor
  · intro x hx
    apply bound x hx
    intro y z hy hz
    linarith [(h x y hy).1.2.1, (h x z hz).2.1]
  · intro x hx
    apply other x hx
    intro y z hy hz
    have heq : a / r = 1 / r * a := by ring
    linarith [(h x y hy).2.2.1.2.1, (h x z hz).2.2.1.1]
  · intro x hx
    apply bound x hx
    intro y z hy hz
    linarith [(h x y hy).1.2.2, (h x z hz).2.1]
  · intro x hx
    apply other x hx
    intro y z hy hz
    linarith [(h x y hy).2.2.2, (h x z hz).2.2.1.1]
  · intro x hx
    apply bound x hx
    intro y z hy hz
    linarith [(h x y hy).1.2.2, (h x z hz).1.1]

end
end VibeMath

-- From VibeMath/Tent.lean

/-!
Horizontal sections of the triangle and its reflected intersection.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

/-- An affine triangle of unit base and unit height. -/
def tent (t : ℝ) : Set XY :=
  {z | z.2 ∈ Icc (0 : ℝ) 1 ∧ t * z.2 ≤ z.1 ∧ z.1 ≤ 1 - (1 - t) * z.2}

def mirror (c : ℝ) (z : XY) : XY := (c - z.1, z.2)

def cap (t c : ℝ) := tent t ∩ mirror c ⁻¹' tent t

variable {t c : ℝ} {s : Set XY}

lemma compact_tent (ht : t ∈ Icc (0 : ℝ) 1) : IsCompact (tent t) := by
  apply (isCompact_Icc (a := (0 : XY)) (b := (1, 1))).of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le (by fun_prop) continuous_fst).inter (isClosed_le continuous_fst (by fun_prop)))
  · rintro ⟨x, y⟩ ⟨⟨hy, hy'⟩, hl, hr⟩
    exact ⟨⟨(mul_nonneg ht.1 hy).trans hl, hy⟩, ⟨hr.trans
      (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ht.2) hy)), hy'⟩⟩

lemma compact_cap (ht : t ∈ Icc (0 : ℝ) 1) (c : ℝ) : IsCompact (cap t c) :=
  (compact_tent ht).inter_right ((compact_tent ht).isClosed.preimage
    (show Continuous (mirror c) by unfold mirror; fun_prop))

lemma area_swap (hs : IsCompact s) : volume.real (Prod.swap ⁻¹' s) = volume.real s := by
  have h : MeasurePreserving (@Prod.swap ℝ ℝ) volume volume := Measure.measurePreserving_swap
  exact congrArg ENNReal.toReal (h.measure_preimage hs.measurableSet.nullMeasurableSet)

lemma horizontal_area {a b : ℝ} (hs : IsCompact s) (hab : a ≤ b)
    (h : ∀ u ∈ s, u.2 ∈ Icc a b) :
    volume.real s = ∫ y in a..b, lengthAt (Prod.swap ⁻¹' s) y := by
  rw [← area_swap hs]
  apply section_interval _ hab (fun u hu ↦ h u.swap hu)
  exact (Homeomorph.prodComm ℝ ℝ).isCompact_preimage.mpr hs

lemma area_tent (ht : t ∈ Icc (0 : ℝ) 1) : volume.real (tent t) = 1 / 2 := by
  rw [horizontal_area (compact_tent ht) zero_le_one (fun _ h ↦ h.1)]
  calc
    _ = ∫ y in (0 : ℝ)..1, -1 * y + 1 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro y hy
      have hi : sectionAt (Prod.swap ⁻¹' tent t) y = Icc (t * y) (1 - (1 - t) * y) := by
        ext x
        simp [sectionAt, tent, hy.1, hy.2]
      rw [lengthAt, hi, Real.volume_real_Icc_of_le (by linarith [hy.2])]
      ring
    _ = _ := by rw [affine_integral]; norm_num

lemma horizontal_cap {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    lengthAt (Prod.swap ⁻¹' cap t c) y = overlap (1 - 2 * t) c y := by
  let l := t * y
  let u := 1 - (1 - t) * y
  have hi : sectionAt (Prod.swap ⁻¹' cap t c) y = Icc (max l (c - u)) (min u (c - l)) := by
    ext x
    change (y ∈ Icc (0 : ℝ) 1 ∧ l ≤ x ∧ x ≤ u) ∧
      (y ∈ Icc (0 : ℝ) 1 ∧ l ≤ c - x ∧ c - x ≤ u) ↔ _
    simp only [mem_Icc, max_le_iff, le_min_iff, hy.1, hy.2, true_and]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> constructor <;> constructor <;> linarith
  rw [lengthAt, hi, Real.volume_real_Icc, max_comm]
  unfold overlap
  congr 1
  dsimp [l, u]
  rw [abs_eq_max_neg]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem area_cap (ht : t ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    volume.real (cap t c) = ∫ y in (0 : ℝ)..1, overlap (1 - 2 * t) c y := by
  rw [horizontal_area (compact_cap ht c) zero_le_one (fun _ h ↦ h.1.1)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ hy ↦ horizontal_cap hy

lemma vertical_tent (ht : 0 < t) (ht' : t < 1) (x : ℝ) :
    sectionAt (tent t) x = Icc 0 (min 1 (min (x / t) ((1 - x) / (1 - t)))) := by
  ext y
  change (y ∈ Icc (0 : ℝ) 1 ∧ t * y ≤ x ∧ x ≤ 1 - (1 - t) * y) ↔ _
  simp only [mem_Icc, le_min_iff, le_div_iff₀ ht, le_div_iff₀ (sub_pos.mpr ht')]
  constructor <;> intro h <;> rcases h with ⟨_, _, _⟩ <;> grind

/-- A symmetric length profile fits below both roofs point by point. -/
theorem symmetric_area_le_cap (ht : 0 < t) (ht' : t < 1) (hs : IsCompact s)
    (sub : s ⊆ tent t) (sym : ∀ x, lengthAt s x = lengthAt s (c - x)) :
    volume.real s ≤ volume.real (cap t c) := by
  have hT := compact_tent (t := t) ⟨ht.le, ht'.le⟩
  have hC := compact_cap (t := t) ⟨ht.le, ht'.le⟩ c
  rw [(section_integral hs).2, (section_integral hC).2]
  apply integral_mono (section_integral hs).1 (section_integral hC).1
  intro x
  have hle (w : ℝ) : lengthAt s w ≤ lengthAt (tent t) w :=
    measureReal_mono (show sectionAt s w ⊆ sectionAt (tent t) w from fun _ hy ↦ sub hy)
      (compact_section hT w).measure_lt_top.ne
  have hi : sectionAt (cap t c) x = sectionAt (tent t) x ∩ sectionAt (tent t) (c - x) := rfl
  have htotal : sectionAt (tent t) x ⊆ sectionAt (tent t) (c - x) ∨
      sectionAt (tent t) (c - x) ⊆ sectionAt (tent t) x := by
    rw [vertical_tent ht ht', vertical_tent ht ht']
    exact (le_total _ _).imp (Icc_subset_Icc le_rfl) (Icc_subset_Icc le_rfl)
  rcases htotal with h | h
  · unfold lengthAt
    rw [hi, inter_eq_left.mpr h]
    exact hle x
  · rw [sym x]
    unfold lengthAt
    rw [hi, inter_eq_right.mpr h]
    exact hle (c - x)

lemma reflected_area_le (hs : IsCompact s) (sub : s ⊆ tent (1 - d))
    (sym : ∀ x, lengthAt s x = lengthAt s (c - x)) : 2 * volume.real s ≤ cutoff := by
  have ht : 0 < 1 - d := by linarith [d_bounds.2]
  have ht' : 1 - d < 1 := by linarith [d_pos]
  have hb := symmetric_area_le_cap ht ht' hs sub sym
  rw [area_cap ⟨ht.le, ht'.le⟩] at hb
  have h := reflection_bound (X := 1 - 2 * (1 - d)) (by linarith [d_bounds.1])
    (by linarith [d_bounds.2]) c
  unfold cutoff
  rw [show 1 + 2 * d = 2 + (1 - 2 * (1 - d)) by ring]
  linarith

lemma area_cap_swap (ht : t ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    volume.real (cap t c) = volume.real (cap (1 - t) (2 - c)) := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [area_cap ht, area_cap ht']
  apply intervalIntegral.integral_congr
  intro y _
  unfold overlap
  rw [show 1 - (2 - c) - (1 - 2 * (1 - t)) * y = -(1 - c - (1 - 2 * t) * y) by ring, abs_neg]

lemma symmetric_bound (ht : t = 1 - d ∨ t = d) (hs : IsCompact s) (sub : s ⊆ tent t)
    (sym : ∀ x, lengthAt s x = lengthAt s (c - x)) : 2 * volume.real s ≤ cutoff := by
  rcases ht with rfl | rfl
  · exact reflected_area_le hs sub sym
  have ht : d < 1 := by linarith [d_bounds.2]
  have hb := symmetric_area_le_cap d_pos ht hs sub sym
  rw [area_cap_swap ⟨d_pos.le, ht.le⟩,
    area_cap ⟨by linarith, by linarith [d_pos]⟩] at hb
  have h := reflection_bound (X := 1 - 2 * (1 - d)) (by linarith [d_bounds.1])
    (by linarith [d_bounds.2]) (2 - c)
  unfold cutoff
  rw [show 1 + 2 * d = 2 + (1 - 2 * (1 - d)) by ring]
  linarith

lemma section_transport (v : ℝ → ℝ → ℝ)
    (hv : ∀ x y z, |v x y - v x z| = |y - z|) (x : ℝ) :
    lengthAt ((fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s) x = lengthAt s (c - x) := by
  have he : sectionAt ((fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s) x =
      v (c - x) '' sectionAt s (c - x) := by
    ext y
    constructor
    · rintro ⟨⟨u, w⟩, hw, eq⟩
      change (c - u, v u w) = (x, y) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      rw [sub_sub_cancel]
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(c - x, w), hw, by simp⟩
  have hi : Isometry (v (c - x)) := Isometry.of_dist_eq fun y z ↦ by
    rw [Real.dist_eq, Real.dist_eq, hv]
  unfold lengthAt Measure.real
  rw [he, ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ),
    hi.euclideanHausdorffMeasure_image]

/-- Horizontal reversal allows an arbitrary vertical displacement on each line. -/
theorem reversed_sections_bound (ht : t = 1 - d ∨ t = d) (hs : IsCompact s)
    (v : ℝ → ℝ → ℝ) (hv : ∀ x y z, |v x y - v x z| = |y - z|)
    (hc : Continuous fun z : XY ↦ v z.1 z.2)
    (sub : s ⊆ tent t) (img : (fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s ⊆ tent t)
    (sep : Disjoint s ((fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s)) :
    4 * volume.real s ≤ cutoff := by
  let u := (fun z : XY ↦ (c - z.1, v z.1 z.2)) '' s
  have hu : IsCompact u := hs.image ((continuous_const.sub continuous_fst).prodMk hc)
  have he (x : ℝ) : lengthAt u x = lengthAt s (c - x) := section_transport v hv x
  have hm : volume.real u = volume.real s := by
    rw [(section_integral hu).2, (section_integral hs).2]
    simp_rw [he]
    exact integral_sub_left_eq_self _ _ _
  have hadd (x : ℝ) : lengthAt (s ∪ u) x = lengthAt s x + lengthAt s (c - x) := by
    rw [← he]
    have hd : Disjoint (sectionAt s x) (sectionAt u x) :=
      disjoint_left.mpr fun _ hy hz ↦ disjoint_left.mp sep (show (_, _) ∈ s from hy) hz
    exact measureReal_union hd
      (compact_section hu x).measurableSet (compact_section hs x).measure_lt_top.ne
      (compact_section hu x).measure_lt_top.ne
  have hb := symmetric_bound (c := c) ht (hs.union hu) (union_subset sub img)
    (fun x ↦ by rw [hadd, hadd, sub_sub_cancel, add_comm])
  rw [measureReal_union sep hu.measurableSet hs.measure_lt_top.ne hu.measure_lt_top.ne, hm] at hb
  linarith

lemma tent_parameters (ht : t = 1 - d ∨ t = d) :
    0 < t ∧ t < 1 ∧ tentRatio (t / (1 - t)) := by
  have hd := d_bounds
  rcases ht with rfl | rfl
  · refine ⟨by linarith, by linarith, Or.inl ?_⟩
    rw [div_eq_iff (by linarith : 1 - (1 - d) ≠ 0)]
    unfold d
    nlinarith [radical]
  · refine ⟨d_pos, by linarith, Or.inr ?_⟩
    rw [div_eq_iff (by linarith : 1 - d ≠ 0)]
    unfold d
    nlinarith [radical]

lemma tent_scale (ht : 0 < t) (ht' : t < 1) {x y : ℝ} (h : (x, y) ∈ tent t) :
    inTent (t / (1 - t)) x ((1 - t) * y) := by
  obtain ⟨hy, hl, hr⟩ := h
  change t * y ≤ x at hl
  change x ≤ 1 - (1 - t) * y at hr
  refine ⟨mul_nonneg (sub_nonneg.mpr ht'.le) hy.1, ?_, by linarith⟩
  have h1 := sub_pos.mpr ht'
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hl h1.le]

/-- Both signs of horizontal motion, with any vertical shear or reversal.
The sets in the proof are strictly separated to allow a small perturbation. -/
theorem triangular_bound {e u α β b : ℝ} (ht : t = 1 - d ∨ t = d)
    (hs : IsCompact s) (hconv : Convex ℝ s) (hne : s.Nonempty)
    (he : e = 1 ∨ e = -1) (v : ℝ → ℝ → ℝ)
    (hv : ∀ x y z, |v x y - v x z| = |y - z|)
    (hc : Continuous fun z : XY ↦ v z.1 z.2)
    (ha : 0 ≤ α) (hb : 0 < β)
    (fit : ∀ x y, (x, y) ∈ s → (x, y) ∈ tent t ∧ (e * x + u, v x y) ∈ tent t ∧
      b ≤ α*x+β*y ∧ α*(e * x + u)+β*v x y < b) :
    4 * volume.real s ≤ cutoff := by
  rcases he with rfl | rfl
  · obtain ⟨ht₀, ht₁, hr⟩ := tent_parameters ht
    have hD := sub_pos.mpr ht₁
    have hscale : 1 + t / (1 - t) = 1 / (1 - t) := by field_simp; ring
    have hh := translated_sections_bound (a := -u) (b := (1 - t) * b/β)
      (p := (1 - t)*α/β) hr (by positivity) hD hs hconv hne v hv
    rw [hscale, show 4 * (1 / (1 - t)) * ((1 - t) * volume.real s) = 4 * volume.real s by
      field_simp] at hh
    apply hh
    intro x y hy
    obtain ⟨h1, h2, h3, h4⟩ := fit x y hy
    simp only [one_mul] at h2 h4
    rw [sub_neg_eq_add]
    refine ⟨tent_scale ht₀ ht₁ h1, ?_, tent_scale ht₀ ht₁ h2, ?_⟩
    · field_simp
      linarith [mul_le_mul_of_nonneg_left h3 hD.le]
    · field_simp
      linarith [mul_le_mul_of_nonneg_left h4.le hD.le]
  · simp only [neg_one_mul, neg_add_eq_sub] at fit
    apply reversed_sections_bound (c := u) ht hs v hv hc
    · exact fun ⟨x, y⟩ h ↦ (fit x y h).1
    · rintro _ ⟨⟨x, y⟩, h, rfl⟩
      exact (fit x y h).2.1
    · apply disjoint_left.mpr
      rintro _ h₁ ⟨⟨x, y⟩, h₂, rfl⟩
      exact (fit x y h₂).2.2.2.not_ge (fit _ _ h₁).2.2.1

end
end VibeMath

-- From VibeMath/Frame.lean

/-!
Euclidean frames and the change of variables from product coordinates.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

def vec (x y : ℝ) : Plane := !₂[x, y]

lemma vec_ext {v w : Plane} (hx : v 0 = w 0) (hy : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

lemma vec_eta (v : Plane) : vec (v 0) (v 1) = v := vec_ext rfl rfl

lemma plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

def frame (o X Y : Plane) (z : XY) := z.1 • X + z.2 • Y + o

lemma frame_continuous (o X Y : Plane) : Continuous (frame o X Y) := by
  unfold frame
  fun_prop

lemma frame_combo (o X Y : Plane) (z w : XY) (a b : ℝ) (h : a + b = 1) :
    frame o X Y (a • z + b • w) = a • frame o X Y z + b • frame o X Y w := by
  ext i
  simp [frame]
  linear_combination -(o i) * h

lemma frame_convex (o X Y : Plane) {s : Set XY} (hs : Convex ℝ s) :
    Convex ℝ (frame o X Y '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨_, hs hx hy ha hb hab, frame_combo _ _ _ _ _ _ _ hab⟩

lemma frame_preimage_convex (o X Y : Plane) {s : Set Plane} (hs : Convex ℝ s) :
    Convex ℝ (frame o X Y ⁻¹' s) := by
  intro x hx y hy a b ha hb hab
  rw [mem_preimage, frame_combo _ _ _ _ _ _ _ hab]
  exact hs hx hy ha hb hab

def axes (X Y : Plane) : Plane →ₗ[ℝ] Plane where
  toFun z := z 0 • X + z 1 • Y
  map_add' x y := by simp [add_smul]; abel
  map_smul' a x := by simp [smul_add, mul_smul]

def jac (X Y : Plane) := |LinearMap.det (axes X Y)|

/-- The determinant of the coordinate vectors, so `jac X Y = |cross X Y|`. -/
def cross (X Y : Plane) : ℝ := X 0 * Y 1 - X 1 * Y 0

lemma det_axes (X Y : Plane) : LinearMap.det (axes X Y) = cross X Y := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, axes, cross]
  ring

lemma jac_eq (X Y : Plane) : jac X Y = |cross X Y| := by rw [jac, det_axes]

lemma coordinate_area (s : Set XY) :
    volume ((fun z : XY ↦ vec z.1 z.2) '' s) = volume s := by
  have he : (fun z : XY ↦ vec z.1 z.2) '' s = (fun v : Plane ↦ (v 0, v 1)) ⁻¹' s := by
    ext v
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact h
    · exact fun hv ↦ ⟨(v 0, v 1), hv, vec_eta v⟩
  rw [he]
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  exact hp.measure_preimage_emb e.measurableEmbedding s

/-- The same determinant occurs in the numerator and denominator of coverage. -/
theorem frame_area (o X Y : Plane) (s : Set XY) :
    volume.real (frame o X Y '' s) = jac X Y * volume.real s := by
  have he : frame o X Y '' s =
      (fun v ↦ v + o) '' (axes X Y '' ((fun z : XY ↦ vec z.1 z.2) '' s)) := by
    rw [image_image, image_image]
    rfl
  rw [he]
  have htrans (u : Set Plane) : volume.real ((fun v ↦ v + o) '' u) = volume.real u :=
    motion_area (IsometryEquiv.addRight o) u
  rw [htrans]
  unfold Measure.real jac
  rw [Measure.addHaar_image_linearMap, coordinate_area, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

lemma frame_bijective {X Y : Plane} (o : Plane) (h : 0 < jac X Y) :
    Function.Bijective (frame o X Y) := by
  have hd := abs_pos.mp h
  let e := (axes X Y).equivOfDetNeZero hd
  constructor
  · intro x y he
    have hh : e (vec x.1 x.2) = e (vec y.1 y.2) := by
      apply add_right_cancel (b := o)
      exact he
    have hv := e.injective hh
    exact Prod.ext (congrArg (fun v : Plane ↦ v 0) hv) (congrArg (fun v : Plane ↦ v 1) hv)
  · intro v
    obtain ⟨w, hw⟩ := e.surjective (v - o)
    refine ⟨(w 0, w 1), ?_⟩
    change e w + o = v
    rw [hw, sub_add_cancel]

def wedge := {z : XY | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

/-- Barycentric coordinates of a point of the closed affine simplex. -/
theorem triangle_image (T : Triangle) :
    T.closedInterior =
      frame (T.points 0) (T.points 1 - T.points 0) (T.points 2 - T.points 0) '' wedge := by
  ext v
  constructor
  · rintro ⟨w, hw, hb, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    rw [Fin.sum_univ_three] at hw ⊢
    refine ⟨(w 1, w 2), ⟨(hb 1).1, (hb 2).1, ?_⟩, ?_⟩
    · dsimp
      linarith [(hb 0).1]
    · ext i
      simp [frame]
      linear_combination -(T.points 0 i) * hw
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    let w : Fin 3 → ℝ := ![1 - x - y, x, y]
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    refine ⟨w, hw, ?_, ?_⟩
    · change 0 ≤ x at hx
      change 0 ≤ y at hy
      change x + y ≤ 1 at hxy
      intro i
      fin_cases i <;> simp [w] <;> constructor <;> linarith
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
      ext i
      simp [frame, w]
      ring

lemma wedge_eq_tent : wedge = tent 0 := by
  ext ⟨x, y⟩
  simp only [wedge, tent, mem_setOf_eq, mem_Icc, zero_mul, sub_zero, one_mul]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨⟨hy, by linarith⟩, hx, by linarith⟩
  · rintro ⟨⟨hy, -⟩, hx, hxy⟩
    exact ⟨hx, hy, by linarith⟩

lemma wedge_area : volume.real wedge = 1 / 2 := by
  rw [wedge_eq_tent]
  exact area_tent ⟨le_rfl, zero_le_one⟩

/-- Affine independence of the vertices: the two edge vectors at the first vertex
are linearly independent. -/
lemma triangle_cross_ne (T : Triangle) :
    cross (T.points 1 - T.points 0) (T.points 2 - T.points 0) ≠ 0 := by
  have hind := T.independent
  rw [affineIndependent_iff_of_fintype] at hind
  set X := T.points 1 - T.points 0 with hX
  set Y := T.points 2 - T.points 0 with hY
  have key : ∀ a b : ℝ, a • X + b • Y = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hw : ∑ i, (![-(a + b), a, b] : Fin 3 → ℝ) i = 0 := by
      simp [Fin.sum_univ_three]
    have h := hind ![-(a + b), a, b] hw (by
      rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three]
      rw [← hab, hX, hY]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, smul_sub]
      module)
    exact ⟨by simpa using h 1, by simpa using h 2⟩
  intro hdet
  unfold cross at hdet
  have h1 := key (Y 1) (-(X 1)) (by
    ext i
    fin_cases i <;> simp <;> linarith)
  have h2 := key (Y 0) (-(X 0)) (by
    ext i
    fin_cases i <;> simp <;> linarith)
  have h3 := key 1 0 (by
    ext i
    fin_cases i <;> simp <;> linarith [neg_eq_zero.mp h1.2, neg_eq_zero.mp h2.2])
  exact one_ne_zero h3.1

lemma triangle_area_pos (T : Triangle) : 0 < volume.real T.closedInterior := by
  rw [triangle_image, frame_area, wedge_area, jac_eq]
  exact mul_pos (abs_pos.mpr (triangle_cross_ne T)) (by norm_num)

lemma jac_pos_of_image {T : Triangle} {o X Y : Plane} {s : Set XY}
    (he : T.closedInterior = frame o X Y '' s) : 0 < jac X Y := by
  have hp := triangle_area_pos T
  rw [he, frame_area] at hp
  exact pos_of_mul_pos_left hp measureReal_nonneg

/-- Frame changes cancel in all ratios once the triangle has positive area. -/
theorem coverage_frame {T : Triangle} (p : Packing T) {o X Y : Plane} {s q : Set XY}
    (he : T.closedInterior = frame o X Y '' s) (hq : p.piece = frame o X Y '' q) :
    coverage p = 2 * volume.real q / volume.real s := by
  have hj := jac_pos_of_image he
  rw [coverage_eq, hq, he, frame_area, frame_area, mul_left_comm 2, mul_div_mul_left _ _ hj.ne']

end
end VibeMath

-- From VibeMath/Shrink.lean

/-!
Enlargement and renormalization for the finite - altitude estimate.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

open scoped Pointwise

def squeeze (m : ℝ) (z : XY) : XY :=
  ((z.1 + 3 * m) / (1 + 6 * m), (z.2 + m) / (1 + 6 * m))

lemma squeeze_continuous (m : ℝ) : Continuous (squeeze m) := by unfold squeeze; fun_prop

lemma squeeze_convex {s : Set XY} (hs : Convex ℝ s) (m : ℝ) :
    Convex ℝ (squeeze m '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨_, hs hx hy ha hb hab, ?_⟩
  have h : 1 = a + b := hab.symm
  apply Prod.ext <;> simp [squeeze, div_eq_mul_inv] <;>
    first | linear_combination -3 * m * (1 + 6 * m)⁻¹ * hab | linear_combination -m * (1 + 6 * m)⁻¹ * hab

lemma squeeze_area (s : Set XY) {m : ℝ} (hm : 0 ≤ m) :
    volume.real (squeeze m '' s) = volume.real s / (1 + 6 * m) ^ 2 := by
  let a : XY := (3 * m, m)
  have he : squeeze m '' s = (1 / (1 + 6 * m)) • ((fun z ↦ z + a) '' s) := by
    change _ = (fun z : XY ↦ (1 / (1 + 6 * m)) • z) '' _
    rw [image_image]
    apply congrArg (fun f : XY → XY ↦ f '' s)
    funext z
    apply Prod.ext <;> simp [squeeze, a] <;> ring
  have htr : volume ((fun z ↦ z + a) '' s) = volume s := by
    rw [show (fun z ↦ z + a) '' s = (fun z ↦ z + (-a)) ⁻¹' s by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa
      · intro hz
        exact ⟨_, hz, by simp⟩]
    exact measure_preimage_add_right volume (-a) s
  unfold Measure.real
  rw [he, Measure.addHaar_smul_of_nonneg _ (by positivity), htr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [XY, Module.finrank_prod]
  ring

lemma squeeze_mem {x y u v t m : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m)
    (hz : (x, y) ∈ tent t) (hu : |u - x| ≤ m) (hv : |v - y| ≤ m) :
    squeeze m (u, v) ∈ tent t := by
  obtain ⟨⟨hy, hy'⟩, hl, hr⟩ := hz
  obtain ⟨hu, hu'⟩ := abs_le.mp hu
  obtain ⟨hv, hv'⟩ := abs_le.mp hv
  have hd : 0 < 1 + 6 * m := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hv' ht.1
  have h₂ := mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr ht.2)
  have h₃ := mul_le_mul_of_nonneg_right ht.2 hm
  have h₄ := mul_nonneg ht.1 hm
  simp only [tent, squeeze, mem_setOf_eq, mem_Icc] at *
  refine ⟨⟨by exact div_nonneg (by linarith) hd.le, ?_⟩, ?_, ?_⟩ <;> field_simp <;> linarith

/-- A uniform enlargement preserves separation after rounding the two diagonal
entries to signs. The auxiliary motion may shear or reverse the verticals. -/
theorem squeeze_bound {s : Set XY} {t e u m α β b : ℝ}
    (ht : t = 1 - d ∨ t = d) (hm : 0 ≤ m)
    (hs : IsCompact s) (hc : Convex ℝ s) (hn : s.Nonempty)
    (he : e = 1 ∨ e = -1) (v : ℝ → ℝ → ℝ)
    (hv : ∀ x y z, |v x y - v x z| = |y - z|)
    (hcont : Continuous fun z : XY ↦ v z.1 z.2)
    (ha : 0 ≤ α) (hb : 0 < β)
    (h : ∀ x y, (x, y) ∈ s → (x, y) ∈ tent t ∧ squeeze m (e * x + u, v x y) ∈ tent t ∧
      b ≤ α*x+β*y ∧ α*(e * x + u)+β*v x y < b) :
    4 * volume.real s ≤ cutoff * (1 + 6 * m) ^ 2 := by
  let D := 1 + 6 * m
  have hd : 0 < D := by unfold D; positivity
  let w := fun x y : ℝ ↦ (v (x * D - 3 * m) (y * D - m) + m) / D
  have hw (x y z : ℝ) : |w x y - w x z| = |y - z| := by
    unfold w
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, hv, sub_sub_sub_cancel_right,
      ← sub_mul, abs_mul, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hd.ne')]
  have ht' := tent_parameters ht
  have hfit : ∀ x y, (x, y) ∈ squeeze m '' s → (x, y) ∈ tent t ∧
      (e * x + (u + 3 * m - e * (3 * m)) / D, w x y) ∈ tent t ∧
      (b+α*(3 * m)+β*m) / D ≤ α*x+β*y ∧
      α*(e * x + (u + 3 * m - e * (3 * m)) / D)+β*w x y < (b+α*(3 * m)+β*m) / D := by
    rintro _ _ ⟨⟨x, y⟩, hz, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨h1, h2, h3, h4⟩ := h x y hz
    change ((x + 3 * m) / D, (y + m) / D) ∈ tent t ∧ _
    have hw' : w ((x + 3 * m) / D) ((y + m) / D) = (v x y + m) / D := by
      unfold w
      rw [div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne', add_sub_cancel_right, add_sub_cancel_right]
    have hx' : e * ((x + 3 * m) / D) + (u + 3 * m - e * (3 * m)) / D = (e * x + u + 3 * m) / D := by ring
    change _ ∧ (e * ((x + 3 * m) / D)+_, w ((x + 3 * m) / D) ((y + m) / D)) ∈ tent t ∧
      _ ≤ α*((x + 3 * m) / D)+β*((y + m) / D) ∧
      α*(e * ((x + 3 * m) / D)+_)+β*w ((x + 3 * m) / D) ((y + m) / D) < _
    rw [hw', hx']
    refine ⟨squeeze_mem ⟨ht'.1.le, ht'.2.1.le⟩ hm h1 (by simpa) (by simpa), h2, ?_, ?_⟩ <;>
      field_simp <;> linarith
  have hh := triangular_bound ht (hs.image (squeeze_continuous m)) (squeeze_convex hc m)
    (hn.image _) he w hw (by
      have hf : Continuous fun z : XY ↦ (z.1 * D - 3 * m, z.2 * D - m) := by fun_prop
      exact ((hcont.comp hf).add continuous_const).div_const D) ha hb hfit
  rw [squeeze_area s hm, ← mul_div_assoc] at hh
  exact (div_le_iff₀ (by positivity)).mp hh

end
end VibeMath

-- From VibeMath/ThinMotion.lean

/-!
Uniform approximation of a rescaled Euclidean motion on the unit square.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {a b c e h t u v : ℝ} {s : Set XY}

lemma tent_unit (ht : t ∈ Icc (0 : ℝ) 1) {x y : ℝ} (hp : (x, y) ∈ tent t) :
    x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hy, hl, hr⟩ := hp
  exact ⟨⟨(mul_nonneg ht.1 hy.1).trans hl,
    hr.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ht.2) hy.1))⟩, hy⟩

lemma span_controls_shear (hs : IsCompact s) (hc : Convex ℝ s) (hn : s.Nonempty)
    (hbig : 1 / 8 < volume.real s) (he : |e| ≤ 1)
    (hy : ∀ x y, (x, y) ∈ s → y ∈ Icc (0 : ℝ) 1 ∧ c * x + e * y + v ∈ Icc (0 : ℝ) 1) :
    |c| ≤ 16 := by
  obtain ⟨l, r, hlr, hpi⟩ := section_projection hs hc hn
  have hw : 1 / 8 < r - l := by
    have sub : s ⊆ Icc l r ×ˢ Icc (0 : ℝ) 1 := fun ⟨x, y⟩ hz ↦
      ⟨hpi ▸ mem_image_of_mem Prod.fst hz, (hy x y hz).1⟩
    have h := measureReal_mono (μ := volume.prod volume) sub
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    rw [measureReal_prod_prod, Real.volume_real_Icc_of_le hlr,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, mul_one] at h
    exact hbig.trans_le h
  obtain ⟨⟨l, y⟩, hyl, rfl⟩ := (show l ∈ Prod.fst '' s by rw [hpi]; exact left_mem_Icc.mpr hlr)
  obtain ⟨⟨r, z⟩, hzr, rfl⟩ := (show r ∈ Prod.fst '' s by rw [hpi]; exact right_mem_Icc.mpr hlr)
  obtain ⟨⟨hy₁, hy₂⟩, hy₃, hy₄⟩ := hy l y hyl
  obtain ⟨⟨hz₁, hz₂⟩, hz₃, hz₄⟩ := hy r z hzr
  have hdy : |z - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : |e * (z - y)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ he (abs_nonneg _) hdy
  have hh : |c| * (r - l) ≤ 2 := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (show l ≤ r from hlr)), ← abs_mul]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change 1 / 8 < r - l at hw
  nlinarith [abs_nonneg c]

lemma sign_approx {x y : ℝ} (hu : x ^ 2 + y ^ 2 = 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |σ-x| ≤ |y| := by
  have h : |x| + |y| ≥ 1 := by
    nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y),
      abs_nonneg x, abs_nonneg y]
  have hx : |x| ≤ 1 := by nlinarith [sq_abs x, sq_nonneg y]
  rcases le_total 0 x with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h hx
    exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg (by linarith : 0 ≤ 1 - x)]; linarith⟩
  · rw [abs_of_nonpos h₀] at h hx
    exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos (by linarith : -1 - x ≤ 0)]; linarith⟩

/-- Orthogonality in the metric dx² + h² dy². -/
structure FlatOrthogonal (h a b c e : ℝ) : Prop where
  col₁ : a ^ 2 + h ^ 2 * c ^ 2 = 1
  col₂ : b ^ 2 + h ^ 2 * e ^ 2 = h ^ 2
  cross : a * b + h ^ 2 * c * e = 0

lemma FlatOrthogonal.diag (ho : FlatOrthogonal h a b c e) (hh : 0 < h) : e ^ 2 = a ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
  linear_combination a ^ 2 * ho.col₂ - h ^ 2 * e ^ 2 * ho.col₁ - (a * b - h ^ 2 * c * e) * ho.cross

lemma FlatOrthogonal.approx (ho : FlatOrthogonal h a b c e) (hh : 0 < h) (hC : |c| ≤ 16) :
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      |σ-a| ≤ 16 * h ∧ |τ-e| ≤ 16 * h ∧ |b| ≤ h := by
  have hbound : |h * c| ≤ 16 * h := by rw [abs_mul, abs_of_pos hh]; nlinarith
  obtain ⟨σ, hσ, ha⟩ := sign_approx (x := a) (y := h * c) (by rw [mul_pow]; exact ho.col₁)
  obtain ⟨τ, hτ, he⟩ := sign_approx (x := e) (y := h * c)
    (by rw [ho.diag hh, mul_pow]; exact ho.col₁)
  exact ⟨σ, τ, hσ, hτ, ha.trans hbound, he.trans hbound, by nlinarith [ho.col₂, sq_abs b, sq_nonneg (h * e)]⟩

lemma rounded_coordinate {σ x y r : ℝ} (hh : 0 < h) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (ha : |σ-a| ≤ 16 * h) (hb : |b| ≤ h) :
    |(σ*x + (r - 20 * h)) - (a * x + b * y + r)| ≤ 40 * h ∧
    (σ*x + (r - 20 * h)) ≤ a * x + b * y + r - 2 * h := by
  have h₁ : |(σ-a) * x| ≤ 16 * h := by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_mul_of_nonneg_right ha hx.1).trans (mul_le_of_le_one_right (by positivity) hx.2)
  have h₂ : |b * y| ≤ h := by
    rw [abs_mul, abs_of_nonneg hy.1]
    exact (mul_le_mul_of_nonneg_right hb hy.1).trans (mul_le_of_le_one_right hh.le hy.2)
  obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅, h₆⟩ := abs_le.mp h₂
  rw [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma strict_shift {α β k x y X Y X' Y' : ℝ}
    (hh : 0 < h) (ha : 0 ≤ α) (hb : 0 ≤ β) (hn : 0 < α+β)
    (hy : 0 ≤ y) (hY : Y ≤ 1)
    (h1 : k ≤ α*x+β*y) (h2 : α*X+β*Y ≤ k)
    (hdx : X' ≤ X - 2 * h) (hdy : Y' ≤ Y - 2 * h) :
    k ≤ α*x + (β+h * (α+β)) * y ∧ α*X'+(β+h * (α+β)) * Y' < k := by
  have hp := mul_pos hh hn
  constructor
  · linarith [mul_nonneg hp.le hy]
  · have hu : Y' ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_left hdx ha, mul_le_mul_of_nonneg_left hdy hb,
      mul_le_of_le_one_right hp.le hu]

theorem flat_bound {α β k : ℝ} (ht : t = 1 - d ∨ t = d) (hh : 0 < h)
    (hs : IsCompact s) (hc : Convex ℝ s) (hn : s.Nonempty)
    (ho : FlatOrthogonal h a b c e)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hnorm : 0 < α+β)
    (fit : ∀ x y, (x, y) ∈ s → (x, y) ∈ tent t ∧
      (a * x + b * y + u, c * x + e * y + v) ∈ tent t ∧
      k ≤ α*x+β*y ∧ α*(a * x + b * y + u)+β*(c * x + e * y + v) ≤ k) :
    4 * volume.real s ≤ cutoff * (1 + 240 * h) ^ 2 := by
  by_cases hbig : 1 / 8 < volume.real s
  case neg =>
    have hk : 1 / 2 ≤ cutoff := by linarith [shallow_bound 0 (by norm_num)]
    have hpos : 0 < cutoff := by linarith
    exact (show 4 * volume.real s ≤ cutoff by linarith).trans
      (le_mul_of_one_le_right hpos.le (by nlinarith))
  obtain ⟨ht₁, ht₂, _⟩ := tent_parameters ht
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht₁.le, ht₂.le⟩
  have he : |e| ≤ 1 := by nlinarith [sq_abs e, ho.diag hh, ho.col₁, sq_nonneg (h * c)]
  have hC := span_controls_shear (v := v) (c := c) hs hc hn hbig he
    (fun x y hz ↦ ⟨(fit x y hz).1.1, (fit x y hz).2.1.1⟩)
  obtain ⟨σ, τ, hσ, hτ, hsa, hte, hb'⟩ := ho.approx hh hC
  let w := fun x y : ℝ ↦ c * x+τ*y + v - 20 * h
  have hw (x y z : ℝ) : |w x y - w x z| = |y - z| := by
    unfold w
    rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul]
    rcases hτ with rfl | rfl <;> simp
  rw [show (240 : ℝ) * h = 6 * (40 * h) by ring]
  apply squeeze_bound (u := u - 20 * h) (b := k) ht (by positivity) hs hc hn hσ w hw
    (by unfold w; fun_prop) ha (show 0 < β+h * (α+β) by positivity)
  intro x y hz
  obtain ⟨h1, h2, h3, h4⟩ := fit x y hz
  obtain ⟨hx, hy⟩ := tent_unit hti h1
  have dx := rounded_coordinate (r := u) hh hx hy hsa hb'
  have dy : |w x y - (c * x + e * y + v)| ≤ 40 * h ∧ w x y ≤ c * x + e * y + v - 2 * h := by
    have aux := rounded_coordinate (r := c * x + v) (b := 0) hh hy hx hte (by simpa using hh.le)
    unfold w
    rw [abs_le] at aux ⊢
    rcases aux with ⟨⟨_, _⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  exact ⟨h1, squeeze_mem hti (by positivity) h2 dx.1 dy.1,
    strict_shift hh ha hb hnorm hy.1 h2.1.2 h3 h4 dx.2 dy.2⟩

end
end VibeMath

-- From VibeMath/ThinTriangle.lean

/-!
A genuine nondegenerate Euclidean triangle and the exact rescaled motion of each packing.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {o X Y : Plane} {h t : ℝ} {T : Triangle}

theorem tent_frame (o X Y : Plane) (t : ℝ) :
    frame o X (t • X + Y) '' wedge = frame o X Y '' tent t := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,⟨h₁,h₂,h₃⟩,rfl⟩
    change 0 ≤ x at h₁
    change 0 ≤ y at h₂
    change x+y ≤ 1 at h₃
    refine ⟨(x+t*y,y), ?_, ?_⟩
    · simp only [tent, mem_setOf_eq, mem_Icc]
      exact ⟨⟨h₂, by linarith⟩, by linarith, by linarith⟩
    · ext i
      simp [frame]
      ring
  · rintro ⟨⟨x,y⟩,⟨⟨hy,_⟩,hl,hr⟩,rfl⟩
    refine ⟨(x-t*y,y), ⟨sub_nonneg.mpr hl, hy, ?_⟩, ?_⟩
    · change x ≤ 1-(1-t)*y at hr
      dsimp
      linarith
    · ext i
      simp [frame]
      ring

def skinny (hh : 0 < h) : Triangle where
  points := ![0, vec 1 0, vec (1-d) h]
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hs
    rw [Finset.weightedVSub_eq_linear_combination _ hw,Fin.sum_univ_three] at hs
    have hx := congrArg (fun z : Plane ↦ z 0) hs
    have hy := congrArg (fun z : Plane ↦ z 1) hs
    simp [vec] at hx hy
    have hz : w 2 = 0 := by simpa [hh.ne'] using hy
    simp [hz] at hx
    rw [Fin.sum_univ_three] at hw
    intro i
    fin_cases i <;> simp <;> linarith

lemma skinny_image (hh : 0 < h) :
    (skinny hh).closedInterior = frame 0 (vec 1 0) (vec 0 h) '' tent (1-d) := by
  rw [triangle_image, ← tent_frame]
  have he : vec (1-d) h = (1-d) • vec 1 0 + vec 0 h := by
    apply vec_ext <;> simp [vec]
  change frame 0 (vec 1 0 - 0) (vec (1-d) h - 0) '' wedge = _
  rw [sub_zero,sub_zero,he]

lemma skinny_image_rev (hh : 0 < h) :
    (skinny hh).closedInterior = frame (vec 1 0) (-(vec 1 0)) (vec 0 h) '' tent d := by
  rw [skinny_image]
  have he (x y : ℝ) :
      frame (vec 1 0) (-(vec 1 0)) (vec 0 h) (1-x,y) =
        frame 0 (vec 1 0) (vec 0 h) (x,y) := by
    ext i
    simp [frame]
    ring
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    refine ⟨(1-x,y),?_,he _ _⟩
    simp only [tent,mem_setOf_eq] at hz ⊢
    exact ⟨hz.1,by linarith [hz.2.2],by linarith [hz.2.1]⟩
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    refine ⟨(1-x,y),?_,by rw [← he, sub_sub_cancel]⟩
    simp only [tent,mem_setOf_eq] at hz ⊢
    exact ⟨hz.1,by linarith [hz.2.2],by linarith [hz.2.1]⟩

lemma frame_motion (o X Y : Plane) (g : Plane ≃ᵢ Plane) (hj : 0 < jac X Y) :
    ∃ a b c e u v : ℝ, ∀ x y : ℝ, g (frame o X Y (x,y)) =
      frame o X Y (a*x+b*y+u,c*x+e*y+v) := by
  have surj := (frame_bijective o hj).2
  obtain ⟨⟨u,v⟩,h₀⟩ := surj (g o)
  obtain ⟨⟨a,c⟩,h₁⟩ := surj (g (X+o))
  obtain ⟨⟨b,e⟩,h₂⟩ := surj (g (Y+o))
  refine ⟨a-u,b-u,c-v,e-v,u,v,fun x y ↦ ?_⟩
  have hg (p : Plane) : g p = g.toRealLinearIsometryEquiv p + g 0 := by simp
  have aff : g (frame o X Y (x,y)) =
      x • (g (X+o) - g o) + y • (g (Y+o) - g o) + g o := by
    rw [hg (frame _ _ _ _), hg (X+o), hg (Y+o), hg o]
    simp only [frame, map_add, map_smul, add_sub_add_right_eq_sub, add_sub_cancel_right]
    abel
  rw [aff,← h₀,← h₁,← h₂]
  ext i
  simp [frame]
  ring

def flatMetric (o X Y : Plane) (h : ℝ) : Prop :=
  ∀ x y z w : ℝ, dist (frame o X Y (x,y)) (frame o X Y (z,w)) ^ 2 =
    (x-z)^2 + h^2*(y-w)^2

lemma flat_motion {a b c e u v : ℝ} (g : Plane ≃ᵢ Plane) (hd : flatMetric o X Y h)
    (hg : ∀ x y, g (frame o X Y (x,y)) = frame o X Y (a*x+b*y+u,c*x+e*y+v)) :
    FlatOrthogonal h a b c e := by
  have q (x y : ℝ) : (a*x+b*y)^2 + h^2*(c*x+e*y)^2 = x^2 + h^2*y^2 := by
    have hq : dist (g (frame o X Y (x,y))) (g (frame o X Y (0,0))) ^ 2 =
        dist (frame o X Y (x,y)) (frame o X Y (0,0)) ^ 2 := by
      rw [g.dist_eq]
    rw [hg,hg,hd,hd] at hq
    simpa using hq
  have h₁ := q 1 0
  have h₂ := q 0 1
  have h₃ := q 1 1
  simp at h₁ h₂ h₃
  exact ⟨h₁,h₂,by linarith⟩

end
end VibeMath

-- From VibeMath/Thin.lean

/-!
# Every packing of a thin triangle

Every packing of the triangle with vertices `(0,0)`, `(1,0)`, `(1-d,h)` covers at most
`cutoff * (1 + 240 h)^2` of it. The separator from Hahn–Banach is written in one of two
frames, after exchanging the copies if necessary, so that both coefficients are nonnegative.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {h : ℝ}

lemma flat_frame (o X : Plane) (h : ℝ) (hX : X 0 ^ 2 = 1) (hX' : X 1 = 0) :
    flatMetric o X (vec 0 h) h := by
  intro x y z w
  rw [plane_dist_sq]
  simp [frame, vec, hX']
  linear_combination (x - z) ^ 2 * hX

lemma functional_frame (f : StrongDual ℝ Plane) (o X Y : Plane) (z : XY) :
    f (frame o X Y z) = z.1 * f X + z.2 * f Y + f o := by
  simp [frame, map_add, map_smul, smul_eq_mul]

/-- One sign pattern of the separator, written in a frame where the triangle is a tent. -/
lemma thin_side {o X Y : Plane} {t : ℝ} (ht : t = 1 - d ∨ t = d) (hh : 0 < h)
    (hm : flatMetric o X Y h) (hj : 0 < jac X Y)
    {P : Set Plane} (g : Plane ≃ᵢ Plane) (hP : IsCompact P) (hc : Convex ℝ P)
    (hn : P.Nonempty)
    (hsub : P ⊆ frame o X Y '' tent t) (himg : g '' P ⊆ frame o X Y '' tent t)
    {α β k : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : 0 < α + β)
    (hlo : ∀ z : XY, frame o X Y z ∈ P → k ≤ α * z.1 + β * z.2)
    (hhi : ∀ z w : XY, frame o X Y z ∈ P → g (frame o X Y z) = frame o X Y w →
      α * w.1 + β * w.2 ≤ k) :
    4 * volume.real P ≤ jac X Y * (cutoff * (1 + 240 * h) ^ 2) := by
  have hbij := frame_bijective o hj
  obtain ⟨ht₁, ht₂, -⟩ := tent_parameters ht
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht₁.le, ht₂.le⟩
  have hin (z : XY) (hz : frame o X Y z ∈ frame o X Y '' tent t) : z ∈ tent t := by
    obtain ⟨w, hw, he⟩ := hz
    rwa [← hbij.1 he]
  have hs_tent : frame o X Y ⁻¹' P ⊆ tent t := fun z hz ↦ hin z (hsub hz)
  have hs : IsCompact (frame o X Y ⁻¹' P) :=
    (compact_tent hti).of_isClosed_subset (hP.isClosed.preimage (frame_continuous o X Y))
      hs_tent
  have hcs : Convex ℝ (frame o X Y ⁻¹' P) := frame_preimage_convex o X Y hc
  have hns : (frame o X Y ⁻¹' P).Nonempty := by
    obtain ⟨p, hp⟩ := hn
    obtain ⟨z, rfl⟩ := hbij.2 p
    exact ⟨z, hp⟩
  obtain ⟨a, b, c, e, u, v, hg⟩ := frame_motion o X Y g hj
  have ho := flat_motion g hm hg
  have hb' := flat_bound (u := u) (v := v) (k := k) ht hh hs hcs hns ho ha hb hab
    (fun x y hxy ↦ ⟨hs_tent hxy, hin _ (by
      rw [← hg]
      exact himg (mem_image_of_mem g hxy)), hlo (x, y) hxy, hhi (x, y) _ hxy (hg x y)⟩)
  have harea : volume.real P = jac X Y * volume.real (frame o X Y ⁻¹' P) := by
    rw [← frame_area, image_preimage_eq P hbij.2]
  rw [harea]
  nlinarith [mul_le_mul_of_nonneg_left hb' hj.le]

lemma skinny_jac (hh : 0 < h) : jac (vec 1 0) (vec 0 h) = h := by
  rw [jac_eq, cross]
  simp [vec, hh.le]

lemma skinny_jac_rev (hh : 0 < h) : jac (-(vec 1 0)) (vec 0 h) = h := by
  rw [jac_eq, cross]
  simp [vec, hh.le]

lemma skinny_area (hh : 0 < h) : volume.real (skinny hh).closedInterior = h / 2 := by
  rw [skinny_image hh, frame_area, skinny_jac hh,
    area_tent ⟨by linarith [d_bounds.2], by linarith [d_pos]⟩]
  ring

/-- The thin-triangle estimate for every packing in the sense of the statement. -/
theorem thin_packing (hh : 0 < h) (p : Packing (skinny hh)) :
    coverage p ≤ cutoff * (1 + 240 * h) ^ 2 := by
  have hT : (skinny hh).closedInterior = frame 0 (vec 1 0) (vec 0 h) '' tent (1 - d) :=
    skinny_image hh
  have hT' : (skinny hh).closedInterior =
      frame (vec 1 0) (-(vec 1 0)) (vec 0 h) '' tent d := skinny_image_rev hh
  have hj : 0 < jac (vec 1 0) (vec 0 h) := by rw [skinny_jac hh]; exact hh
  have hj' : 0 < jac (-(vec 1 0)) (vec 0 h) := by rw [skinny_jac_rev hh]; exact hh
  have hm : flatMetric 0 (vec 1 0) (vec 0 h) h :=
    flat_frame 0 _ h (by simp [vec]) (by simp [vec])
  have hm' : flatMetric (vec 1 0) (-(vec 1 0)) (vec 0 h) h :=
    flat_frame _ _ h (by simp [vec]) (by simp [vec])
  obtain ⟨f, β₀, hf, hlo, hhi⟩ := packing_separator p
  have hPn : p.piece.Nonempty := p.hasInterior.mono interior_subset
  have hgP : volume.real (p.motion '' p.piece) = volume.real p.piece :=
    motion_area p.motion p.piece
  have hgc : IsCompact (p.motion '' p.piece) := p.compact_piece.image p.motion.continuous
  have hgn : (p.motion '' p.piece).Nonempty := hPn.image p.motion
  have hsub : p.piece ⊆ (skinny hh).closedInterior := p.first_inside
  have himg : p.motion '' p.piece ⊆ (skinny hh).closedInterior := p.second_inside
  have hback : p.motion.symm '' (p.motion '' p.piece) = p.piece := by
    rw [image_image]
    simp
  have hF (z : XY) : f (frame 0 (vec 1 0) (vec 0 h) z) =
      z.1 * f (vec 1 0) + z.2 * f (vec 0 h) := by
    rw [functional_frame, map_zero, add_zero]
  have hF' (z : XY) : f (frame (vec 1 0) (-(vec 1 0)) (vec 0 h) z) =
      f (vec 1 0) - z.1 * f (vec 1 0) + z.2 * f (vec 0 h) := by
    rw [functional_frame, map_neg]
    ring
  have hAB : 0 < |f (vec 1 0)| + |f (vec 0 h)| := by
    by_contra hz
    have hA0 := abs_nonneg (f (vec 1 0))
    have hB0 := abs_nonneg (f (vec 0 h))
    have h₁ : f (vec 1 0) = 0 := abs_eq_zero.mp (by linarith)
    have h₂ : f (vec 0 h) = 0 := abs_eq_zero.mp (by linarith)
    apply hf
    ext v
    have hv : v = frame 0 (vec 1 0) (vec 0 h) (v 0, v 1 / h) := by
      apply vec_ext <;> simp [frame, vec] <;> field_simp
    rw [hv, hF, h₁, h₂]
    simp
  have hcov : coverage p = 4 * volume.real p.piece / h := by
    rw [coverage_eq, skinny_area hh]
    field_simp
    ring
  rw [hcov, div_le_iff₀ hh]
  rcases le_total (f (vec 1 0)) 0 with hA | hA <;>
    rcases le_total (f (vec 0 h)) 0 with hB | hB
  · -- the first copy lies on the upper side in the standard frame
    rw [abs_of_nonpos hA, abs_of_nonpos hB] at hAB
    have := thin_side (Or.inl rfl) hh hm hj p.motion p.compact_piece p.convex_piece hPn
      (by rw [← hT]; exact hsub) (by rw [← hT]; exact himg)
      (α := -f (vec 1 0)) (β := -f (vec 0 h)) (k := -β₀) (by linarith) (by linarith)
      (by linarith)
      (fun z hz ↦ by have := hlo _ hz; rw [hF] at this; linarith)
      (fun z w hz hw ↦ by have := hhi _ hz; rw [hw, hF] at this; linarith)
    rw [skinny_jac hh] at this
    linarith
  · -- exchanged copies in the reversed frame
    rw [abs_of_nonpos hA, abs_of_nonneg hB] at hAB
    have := thin_side (Or.inr rfl) hh hm' hj' p.motion.symm hgc (mate_convex p) hgn
      (by rw [← hT']; exact himg) (by rw [hback, ← hT']; exact hsub)
      (α := -f (vec 1 0)) (β := f (vec 0 h)) (k := β₀ - f (vec 1 0)) (by linarith)
      (by linarith) (by linarith)
      (fun z hz ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        have := hhi x hx
        rw [hxz, hF'] at this
        linarith)
      (fun z w hz hw ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        rw [← hxz, IsometryEquiv.symm_apply_apply] at hw
        have := hlo x hx
        rw [hw, hF'] at this
        linarith)
    rw [skinny_jac_rev hh, hgP] at this
    linarith
  · -- original copies in the reversed frame
    rw [abs_of_nonneg hA, abs_of_nonpos hB] at hAB
    have := thin_side (Or.inr rfl) hh hm' hj' p.motion p.compact_piece p.convex_piece hPn
      (by rw [← hT']; exact hsub) (by rw [← hT']; exact himg)
      (α := f (vec 1 0)) (β := -f (vec 0 h)) (k := f (vec 1 0) - β₀) (by linarith)
      (by linarith) (by linarith)
      (fun z hz ↦ by have := hlo _ hz; rw [hF'] at this; linarith)
      (fun z w hz hw ↦ by have := hhi _ hz; rw [hw, hF'] at this; linarith)
    rw [skinny_jac_rev hh] at this
    linarith
  · -- exchanged copies in the standard frame
    rw [abs_of_nonneg hA, abs_of_nonneg hB] at hAB
    have := thin_side (Or.inl rfl) hh hm hj p.motion.symm hgc (mate_convex p) hgn
      (by rw [← hT]; exact himg) (by rw [hback, ← hT]; exact hsub)
      (α := f (vec 1 0)) (β := f (vec 0 h)) (k := β₀) (by linarith) (by linarith)
      (by linarith)
      (fun z hz ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        have := hhi x hx
        rw [hxz, hF] at this
        linarith)
      (fun z w hz hw ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        rw [← hxz, IsometryEquiv.symm_apply_apply] at hw
        have := hlo x hx
        rw [hw, hF] at this
        linarith)
    rw [skinny_jac hh, hgP] at this
    linarith

/-- Thin triangles come arbitrarily close to the cutoff from above. -/
theorem thin (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Triangle, ∀ p : Packing T, coverage p ≤ cutoff + ε := by
  set h := min (1 / 240) (ε / 720) with hh_def
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have h1 : h ≤ 1 / 240 := min_le_left _ _
  have h2 : h ≤ ε / 720 := min_le_right _ _
  refine ⟨skinny hh, fun p ↦ (thin_packing hh p).trans ?_⟩
  have hc : cutoff ≤ 1 := by
    unfold cutoff
    rw [div_le_one (by linarith [d_pos])]
    linarith [d_bounds.1]
  have hc0 : 0 ≤ cutoff := by
    have := d_pos
    unfold cutoff
    positivity
  have hsq : (1 + 240 * h) ^ 2 ≤ 1 + 720 * h := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hc0]

end
end VibeMath

-- From VibeMath/Construct.lean

/-!
# Packings from polygons in triangle coordinates

A compact convex set `q` of positive area in the coordinates of a frame, a coordinate map
that preserves the distances of the frame, and a separating line give a packing in the
exact sense of the statement. Its coverage is the coordinate ratio `2 |q| / |s|`.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563 Metric

/-- A convex set of positive area has interior points. -/
lemma convex_interior_nonempty {S : Set Plane} (hc : Convex ℝ S)
    (hpos : 0 < volume.real S) : (interior S).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hsub : S ⊆ frontier S := by
    intro x hx
    have hx' := subset_closure hx
    rwa [closure_eq_interior_union_frontier, h, empty_union] at hx'
  have hzero : volume S = 0 := measure_mono_null hsub (hc.addHaar_frontier volume)
  rw [Measure.real, hzero] at hpos
  simp at hpos

lemma frame_add (o X Y : Plane) (z w : XY) (t : ℝ) :
    frame o X Y (z + t • w) = frame o X Y z + t • (w.1 • X + w.2 • Y) := by
  simp only [frame, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    add_smul, mul_smul, smul_add]
  abel

/-- The frame as an equivalence of coordinates and points. -/
def frameEquiv (o X Y : Plane) (hj : 0 < jac X Y) : XY ≃ Plane :=
  Equiv.ofBijective _ (frame_bijective o hj)

lemma frameEquiv_apply (o X Y : Plane) (hj : 0 < jac X Y) (z : XY) :
    frameEquiv o X Y hj z = frame o X Y z := rfl

/-- The Euclidean motion induced by a coordinate map preserving the frame distances. -/
def frameMotion (o X Y : Plane) (hj : 0 < jac X Y) (φ ψ : XY → XY)
    (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (hiso : ∀ z w, dist (frame o X Y (φ z)) (frame o X Y (φ w)) =
      dist (frame o X Y z) (frame o X Y w)) : Plane ≃ᵢ Plane where
  toFun p := frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm p))
  invFun p := frameEquiv o X Y hj (ψ ((frameEquiv o X Y hj).symm p))
  left_inv p := by
    simp only [Equiv.symm_apply_apply, hψφ, Equiv.apply_symm_apply]
  right_inv p := by
    simp only [Equiv.symm_apply_apply, hφψ, Equiv.apply_symm_apply]
  isometry_toFun := Isometry.of_dist_eq fun p p' ↦ by
    change dist (frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm p)))
      (frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm p'))) = dist p p'
    rw [frameEquiv_apply, frameEquiv_apply, hiso, ← frameEquiv_apply o X Y hj,
      ← frameEquiv_apply o X Y hj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma frameMotion_frame (o X Y : Plane) (hj : 0 < jac X Y) (φ ψ : XY → XY)
    (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (hiso : ∀ z w, dist (frame o X Y (φ z)) (frame o X Y (φ w)) =
      dist (frame o X Y z) (frame o X Y w)) (z : XY) :
    frameMotion o X Y hj φ ψ hφψ hψφ hiso (frame o X Y z) = frame o X Y (φ z) := by
  change frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm (frameEquiv o X Y hj z))) = _
  rw [Equiv.symm_apply_apply, frameEquiv_apply]

/-- A packing from a convex polygon in frame coordinates. -/
theorem frame_packing {T : Triangle} {o X Y : Plane} {s q : Set XY}
    (hT : T.closedInterior = frame o X Y '' s)
    (hq : IsCompact q) (hc : Convex ℝ q) (hpos : 0 < volume.real q)
    (φ ψ : XY → XY) (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (hiso : ∀ z w, dist (frame o X Y (φ z)) (frame o X Y (φ w)) =
      dist (frame o X Y z) (frame o X Y w))
    (hsub : q ⊆ s) (himg : ∀ z ∈ q, φ z ∈ s)
    {α β κ : ℝ} (hαβ : 0 < α ^ 2 + β ^ 2)
    (hlo : ∀ z ∈ q, α * z.1 + β * z.2 ≤ κ)
    (hhi : ∀ z ∈ q, κ ≤ α * (φ z).1 + β * (φ z).2) :
    ∃ p : Packing T, coverage p = 2 * volume.real q / volume.real s := by
  have hj := jac_pos_of_image hT
  have hbij := frame_bijective o hj
  have hg := frameMotion_frame o X Y hj φ ψ hφψ hψφ hiso
  have himage : frameMotion o X Y hj φ ψ hφψ hψφ hiso '' (frame o X Y '' q) =
      frame o X Y '' (φ '' q) := by
    rw [image_image, image_image]
    simp only [hg]
  refine ⟨⟨frame o X Y '' q, frameMotion o X Y hj φ ψ hφψ hψφ hiso,
    hq.image (frame_continuous o X Y), frame_convex o X Y hc, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply convex_interior_nonempty (frame_convex o X Y hc)
    rw [frame_area]
    exact mul_pos hj hpos
  · rw [hT]
    exact image_mono hsub
  · rw [himage, hT]
    exact image_mono (by rintro _ ⟨z, hz, rfl⟩; exact himg z hz)
  · rw [himage, Set.disjoint_left]
    intro p hp1 hp2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp1 hp2
    obtain ⟨ε₁, hε₁, hb₁⟩ := hp1
    obtain ⟨ε₂, hε₂, hb₂⟩ := hp2
    obtain ⟨z, rfl⟩ := hbij.2 p
    set W : Plane := α • X + β • Y
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    set t := ε / (2 * (‖W‖ + 1))
    have ht : 0 < t := by positivity
    have hsmall : ‖t • W‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      have hW := norm_nonneg W
      calc t * ‖W‖ ≤ ε / 2 := by
            unfold t
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
        _ < ε := by linarith
    have hn₁ : frame o X Y (z + t • (α, β)) ∈ frame o X Y '' q := by
      apply hb₁
      rw [frame_add, mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hsmall.trans_le (min_le_left _ _)
    have hn₂ : frame o X Y (z + (-t) • (α, β)) ∈ frame o X Y '' (φ '' q) := by
      apply hb₂
      rw [frame_add, mem_ball, dist_eq_norm, add_sub_cancel_left, neg_smul, norm_neg]
      exact hsmall.trans_le (min_le_right _ _)
    obtain ⟨z₁, hz₁, he₁⟩ := hn₁
    obtain ⟨z₂, ⟨z₃, hz₃, rfl⟩, he₂⟩ := hn₂
    have e₁ := hbij.1 he₁
    have e₂ := hbij.1 he₂
    have h₁ := hlo z₁ hz₁
    have h₂ := hhi z₃ hz₃
    rw [e₁] at h₁
    rw [e₂] at h₂
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    nlinarith [mul_pos ht hαβ]
  · exact coverage_frame _ hT rfl

end
end VibeMath

-- From VibeMath/Polygon.lean

/-!
# Polygons in coordinates

Closed half-planes, relabelled frames, frame distances, and areas of polygons whose
horizontal sections are intervals with affine endpoints on consecutive height ranges.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

/-- The closed half-plane `α x + β y ≤ c`. -/
def hp (α β c : ℝ) : Set XY := {z | α * z.1 + β * z.2 ≤ c}

lemma mem_hp {α β c : ℝ} {z : XY} : z ∈ hp α β c ↔ α * z.1 + β * z.2 ≤ c := Iff.rfl

lemma hp_convex (α β c : ℝ) : Convex ℝ (hp α β c) :=
  convex_halfSpace_le (f := fun z : XY ↦ α * z.1 + β * z.2)
    ⟨fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun a x ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ c

lemma hp_closed (α β c : ℝ) : IsClosed (hp α β c) :=
  isClosed_le (by fun_prop) continuous_const

lemma compact_of_box {q : Set XY} (hq : IsClosed q) {a b c e : ℝ}
    (h : ∀ z ∈ q, z.1 ∈ Icc a b ∧ z.2 ∈ Icc c e) : IsCompact q :=
  (isCompact_Icc (a := ((a, c) : XY)) (b := (b, e))).of_isClosed_subset hq fun z hz ↦
    ⟨⟨(h z hz).1.1, (h z hz).2.1⟩, ⟨(h z hz).1.2, (h z hz).2.2⟩⟩

/-- Squared inner products in coordinates. -/
def gram (U V : Plane) : ℝ := U 0 * V 0 + U 1 * V 1

lemma frame_dist_sq (o X Y : Plane) (z w : XY) :
    dist (frame o X Y z) (frame o X Y w) ^ 2 =
      (z.1 - w.1) ^ 2 * gram X X + 2 * (z.1 - w.1) * (z.2 - w.2) * gram X Y +
        (z.2 - w.2) ^ 2 * gram Y Y := by
  rw [plane_dist_sq]
  simp only [frame, gram, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma dist_eq_of_sq {a b c e : Plane} (h : dist a b ^ 2 = dist c e ^ 2) :
    dist a b = dist c e :=
  (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h

/-- Two frames describing the same set, related by an explicit change of coordinates. -/
lemma frame_image_eq {o X Y o' X' Y' : Plane} {S S' : Set XY} (f g : XY → XY)
    (hf : ∀ z, frame o' X' Y' (f z) = frame o X Y z) (hfg : ∀ w, f (g w) = w)
    (hS : ∀ z, z ∈ S ↔ f z ∈ S') :
    frame o X Y '' S = frame o' X' Y' '' S' := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨f z, (hS z).1 hz, hf z⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨g w, (hS (g w)).2 (by rwa [hfg]), ?_⟩
    rw [← hf, hfg]

lemma wedge_cycle (A B C : Plane) :
    frame A (B - A) (C - A) '' wedge = frame B (C - B) (A - B) '' wedge := by
  apply frame_image_eq (fun z ↦ (z.2, 1 - z.1 - z.2)) (fun w ↦ (1 - w.1 - w.2, w.1))
  · intro z
    ext i
    simp only [frame, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  · intro w
    ext <;> simp only [] <;> ring
  · intro z
    simp only [wedge, mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, by linarith, by linarith⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨by linarith, h₁, by linarith⟩

lemma wedge_swap (A B C : Plane) :
    frame A (B - A) (C - A) '' wedge = frame A (C - A) (B - A) '' wedge := by
  apply frame_image_eq (fun z ↦ (z.2, z.1)) (fun w ↦ (w.2, w.1))
  · intro z
    simp only [frame]
    abel
  · intro w
    rfl
  · intro z
    simp only [wedge, mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, h₁, by linarith⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, h₁, by linarith⟩

/-- An affine function nonpositive at both ends of an interval is nonpositive on it. -/
lemma affine_le {A B a b y : ℝ} (hy : y ∈ Icc a b) (ha : A * a + B ≤ 0)
    (hb : A * b + B ≤ 0) : A * y + B ≤ 0 := by
  rcases le_total 0 A with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hy.2 h]
  · nlinarith [mul_le_mul_of_nonpos_left hy.1 h]

lemma length_eq {q : Set XY} {y lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x, (x, y) ∈ q ↔ lo ≤ x ∧ x ≤ hi) : lengthAt (Prod.swap ⁻¹' q) y = hi - lo := by
  have he : sectionAt (Prod.swap ⁻¹' q) y = Icc lo hi := by
    ext x
    exact h x
  rw [lengthAt, he, Real.volume_real_Icc_of_le hle]

lemma piece_integral {f : ℝ → ℝ} {a b m c : ℝ} (hab : a ≤ b)
    (hs : ∀ y ∈ Icc a b, f y = m * y + c) :
    ∫ y in a..b, f y = m * ((b ^ 2 - a ^ 2) / 2) + (b - a) * c := by
  rw [intervalIntegral.integral_congr (g := fun y ↦ m * y + c)
    (fun y hy ↦ hs y (by rwa [uIcc_of_le hab] at hy)), affine_integral]

lemma swap_compact {q : Set XY} (hq : IsCompact q) : IsCompact (Prod.swap ⁻¹' q) :=
  (Homeomorph.prodComm ℝ ℝ).isCompact_preimage.mpr hq

/-- Area of a region with an affine section length. -/
lemma area_one {q : Set XY} (hq : IsCompact q) {y₀ y₁ : ℝ} (h₀ : y₀ ≤ y₁)
    (hy : ∀ z ∈ q, z.2 ∈ Icc y₀ y₁) {m₁ c₁ : ℝ}
    (s₁ : ∀ y ∈ Icc y₀ y₁, lengthAt (Prod.swap ⁻¹' q) y = m₁ * y + c₁) :
    volume.real q = m₁ * ((y₁ ^ 2 - y₀ ^ 2) / 2) + (y₁ - y₀) * c₁ := by
  rw [horizontal_area hq h₀ hy, piece_integral h₀ s₁]

/-- Area of a region whose section length is affine on three consecutive ranges. -/
lemma area_three {q : Set XY} (hq : IsCompact q) {y₀ y₁ y₂ y₃ : ℝ}
    (h₀ : y₀ ≤ y₁) (h₁ : y₁ ≤ y₂) (h₂ : y₂ ≤ y₃) (hy : ∀ z ∈ q, z.2 ∈ Icc y₀ y₃)
    {m₁ c₁ m₂ c₂ m₃ c₃ : ℝ}
    (s₁ : ∀ y ∈ Icc y₀ y₁, lengthAt (Prod.swap ⁻¹' q) y = m₁ * y + c₁)
    (s₂ : ∀ y ∈ Icc y₁ y₂, lengthAt (Prod.swap ⁻¹' q) y = m₂ * y + c₂)
    (s₃ : ∀ y ∈ Icc y₂ y₃, lengthAt (Prod.swap ⁻¹' q) y = m₃ * y + c₃) :
    volume.real q = (m₁ * ((y₁ ^ 2 - y₀ ^ 2) / 2) + (y₁ - y₀) * c₁) +
      (m₂ * ((y₂ ^ 2 - y₁ ^ 2) / 2) + (y₂ - y₁) * c₂) +
      (m₃ * ((y₃ ^ 2 - y₂ ^ 2) / 2) + (y₃ - y₂) * c₃) := by
  rw [horizontal_area hq (h₀.trans (h₁.trans h₂)) hy]
  have hint := (section_integral (swap_compact hq)).1
  have hi (a b : ℝ) : IntervalIntegrable (lengthAt (Prod.swap ⁻¹' q)) volume a b :=
    hint.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi y₀ y₁) (hi y₁ y₃),
    ← intervalIntegral.integral_add_adjacent_intervals (hi y₁ y₂) (hi y₂ y₃),
    piece_integral h₀ s₁, piece_integral h₁ s₂, piece_integral h₂ s₃]
  ring

end
end VibeMath

-- From VibeMath/Glide.lean

/-!
# The angle-bisector glide (Section 2.2)

In oblique coordinates along the two sides at a vertex, scaled to equal length, the
triangle is `u, v ≥ 0, u + v / r ≤ 1`. The pentagon below and its image under
`(u, v) ↦ (v, u + 2k)` are separated by `v - u = k` and cover `4 / (3 + r)` of the triangle.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

/-- The triangle `u, v ≥ 0, u + v / r ≤ 1`. -/
def glideTri (r : ℝ) : Set XY := hp (-1) 0 0 ∩ hp 0 (-1) 0 ∩ hp 1 (1 / r) 1

def glideK (r : ℝ) : ℝ := (r - 1) / (r + 3)
def glideM (r : ℝ) : ℝ := (r ^ 2 + r + 2) / (r + 3)
def glideV (r : ℝ) : ℝ := (r + 1) / (r + 3)

/-- The pentagon of the glide, with the redundant bound `v ≤ glideV r`. -/
def gliPiece (r : ℝ) : Set XY :=
  glideTri r ∩ hp 1 r (glideM r) ∩ hp (-1) 1 (glideK r) ∩ hp 0 1 (glideV r)

lemma mem_glideTri {r : ℝ} {z : XY} :
    z ∈ glideTri r ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 / r ≤ 1 := by
  have e : 1 / r * z.2 = z.2 / r := by ring
  simp only [glideTri, mem_inter_iff, mem_hp, e]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma mem_gliPiece {r : ℝ} {z : XY} :
    z ∈ gliPiece r ↔ (0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 / r ≤ 1) ∧
      z.1 + r * z.2 ≤ glideM r ∧ z.2 - z.1 ≤ glideK r ∧ z.2 ≤ glideV r := by
  simp only [gliPiece, mem_inter_iff, mem_hp, mem_glideTri]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    exact ⟨h₁, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨⟨h₁, by linarith⟩, by linarith⟩, by linarith⟩

lemma glideTri_closed (r : ℝ) : IsClosed (glideTri r) :=
  ((hp_closed _ _ _).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)

lemma glideTri_convex (r : ℝ) : Convex ℝ (glideTri r) :=
  ((hp_convex _ _ _).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)

lemma gliPiece_closed (r : ℝ) : IsClosed (gliPiece r) :=
  (((glideTri_closed r).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)).inter
    (hp_closed _ _ _)

lemma gliPiece_convex (r : ℝ) : Convex ℝ (gliPiece r) :=
  (((glideTri_convex r).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)).inter
    (hp_convex _ _ _)

lemma glideTri_area {r : ℝ} (hr : 0 < r) : volume.real (glideTri r) = r / 2 := by
  have hbox : ∀ z ∈ glideTri r, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc 0 r := by
    intro z hz
    obtain ⟨h₁, h₂, h₃⟩ := mem_glideTri.mp hz
    have h₄ : 0 ≤ z.2 / r := div_nonneg h₂ hr.le
    have h₅ : z.2 / r ≤ 1 := by linarith
    exact ⟨⟨h₁, by linarith⟩, h₂, (div_le_one hr).mp h₅⟩
  have hc := compact_of_box (glideTri_closed r) hbox
  rw [area_one hc hr.le (fun z hz ↦ (hbox z hz).2) (m₁ := -(1 / r)) (c₁ := 1)]
  · field_simp
    ring
  · intro y hy
    have hyr : y / r ≤ 1 := (div_le_one hr).mpr hy.2
    rw [length_eq (lo := 0) (hi := 1 - y / r) (by linarith)]
    · ring
    · intro x
      rw [mem_glideTri]
      simp only
      constructor
      · rintro ⟨h₁, -, h₃⟩
        exact ⟨h₁, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁, hy.1, by linarith⟩

section facts

variable {r : ℝ}

lemma glide_facts (hr : 1 ≤ r) :
    0 ≤ glideK r ∧ glideK r ≤ r / (r + 3) ∧ r / (r + 3) ≤ glideV r ∧
    (r - 1 / r) * (r / (r + 3)) = glideM r - 1 ∧ glideM r + glideK r = (1 + r) * glideV r ∧
    (1 + 1 / r) * (r / (r + 3)) = glideV r ∧ glideV r ≤ 1 + glideK r ∧
    glideM r + 2 * glideK r = r ∧ 0 ≤ r - 1 / r ∧ r / (r + 3) ≤ r := by
  have h3 : 0 < r + 3 := by linarith
  have hr0 : 0 < r := by linarith
  unfold glideK glideM glideV
  refine ⟨div_nonneg (by linarith) h3.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) h3.le
  · exact div_le_div_of_nonneg_right (by linarith) h3.le
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
  · rw [div_le_iff₀ h3]
    field_simp
    nlinarith
  · field_simp
    ring
  · rw [sub_nonneg, div_le_iff₀ hr0]
    nlinarith
  · rw [div_le_iff₀ h3]
    nlinarith

end facts

lemma gliPiece_box {r : ℝ} (hr : 1 ≤ r) :
    ∀ z ∈ gliPiece r, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc 0 (glideV r) := by
  intro z hz
  obtain ⟨⟨h₁, h₂, h₃⟩, -, -, h₆⟩ := mem_gliPiece.mp hz
  have : 0 ≤ z.2 / r := div_nonneg h₂ (by linarith)
  exact ⟨⟨h₁, by linarith⟩, h₂, h₆⟩

lemma gliPiece_compact {r : ℝ} (hr : 1 ≤ r) : IsCompact (gliPiece r) :=
  compact_of_box (gliPiece_closed r) (gliPiece_box hr)

lemma gliPiece_area {r : ℝ} (hr : 1 ≤ r) : volume.real (gliPiece r) = r / (r + 3) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hk0, hkm, hmV, hM1, hMk, h1k, hV1, -, hrr, hmr⟩ := glide_facts hr
  set k := glideK r
  set M := glideM r
  set V := glideV r
  set m := r / (r + 3)
  have hbox : ∀ z ∈ gliPiece r, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc 0 V := by
    intro z hz
    obtain ⟨⟨h₁, h₂, h₃⟩, -, -, h₆⟩ := mem_gliPiece.mp hz
    exact ⟨⟨h₁, by linarith [div_nonneg h₂ hr0.le]⟩, h₂, h₆⟩
  have hc := compact_of_box (gliPiece_closed r) hbox
  rw [area_three hc hk0 hkm hmV (fun z hz ↦ (hbox z hz).2) (m₁ := -(1 / r)) (c₁ := 1)
    (m₂ := -(1 + 1 / r)) (c₂ := 1 + k) (m₃ := -(1 + r)) (c₃ := M + k)]
  · unfold k M V m glideK glideM glideV
    field_simp
    ring
  · intro y hy
    have hyr : y / r ≤ 1 := (div_le_one hr0).mpr (by linarith [hy.2])
    have hprod := mul_le_mul_of_nonneg_left (hy.2.trans hkm) hrr
    rw [length_eq (lo := 0) (hi := 1 - y / r) (by linarith)]
    · ring
    · intro x
      rw [mem_gliPiece]
      simp only
      constructor
      · rintro ⟨⟨h₁, -, h₃⟩, -⟩
        exact ⟨h₁, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨h₁, hy.1, by linarith⟩, ?_, by linarith [hy.2], by linarith [hy.2]⟩
        have e : x + r * y = x + y / r + (r - 1 / r) * y := by field_simp; ring
        rw [e]
        linarith
  · intro y hy
    have hprod := mul_le_mul_of_nonneg_left hy.2 hrr
    have hprod' := mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ 1 + 1 / r by positivity)
    have e₁ : y / r = (1 / r) * y := by ring
    rw [length_eq (lo := y - k) (hi := 1 - y / r) (by linarith)]
    · ring
    · intro x
      rw [mem_gliPiece]
      simp only
      constructor
      · rintro ⟨⟨-, -, h₃⟩, -, h₅, -⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨by linarith [hy.1], by linarith [hy.1], by linarith⟩, ?_, by linarith,
          by linarith [hy.2]⟩
        have e : x + r * y = x + y / r + (r - 1 / r) * y := by field_simp; ring
        rw [e]
        linarith
  · intro y hy
    have hprod := mul_le_mul_of_nonneg_left hy.1 hrr
    have hprod' := mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ 1 + r by positivity)
    rw [length_eq (lo := y - k) (hi := M - r * y) (by nlinarith)]
    · ring
    · intro x
      rw [mem_gliPiece]
      simp only
      constructor
      · rintro ⟨-, h₄, h₅, -⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨by linarith [hy.1], by linarith [hy.1], ?_⟩, by linarith, by linarith,
          hy.2⟩
        have e : x + y / r = x + r * y - (r - 1 / r) * y := by field_simp; ring
        rw [e]
        linarith

/-- The glide motion in coordinates. -/
def glideMap (r : ℝ) (z : XY) : XY := (z.2, z.1 + 2 * glideK r)

def glideInv (r : ℝ) (z : XY) : XY := (z.2 - 2 * glideK r, z.1)

/-- The angle-bisector glide at a vertex `V` whose sides to `P` and `Q` have ratio `r ≥ 1`. -/
theorem glide_packing {T : Triangle} {V P Q : Plane} {r : ℝ} (hr : 1 ≤ r)
    (hT : T.closedInterior = frame V (P - V) (Q - V) '' wedge)
    (hlen : gram (Q - V) (Q - V) = r ^ 2 * gram (P - V) (P - V)) :
    ∃ p : Packing T, coverage p = 4 / (3 + r) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hk0, -, -, -, -, -, -, hM2, -, -⟩ := glide_facts hr
  set X := P - V
  set Y := r⁻¹ • (Q - V) with hY
  have hT' : T.closedInterior = frame V X Y '' glideTri r := by
    rw [hT]
    apply frame_image_eq (fun z ↦ (z.1, r * z.2)) (fun w ↦ (w.1, w.2 / r))
    · intro z
      have e : r * z.2 * r⁻¹ = z.2 := by field_simp
      simp only [frame, hY, smul_smul, e]
    · intro w
      ext
      · rfl
      · simp only
        field_simp
    · intro z
      rw [mem_glideTri]
      simp only [wedge, mem_ofPred_eq]
      have e : r * z.2 / r = z.2 := by field_simp
      rw [e]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₁, mul_nonneg hr0.le h₂, h₃⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₁, nonneg_of_mul_nonneg_right (by linarith) hr0, h₃⟩
  have hgram : gram Y Y = gram X X := by
    simp only [hY, gram, PiLp.smul_apply, smul_eq_mul] at hlen ⊢
    field_simp
    linear_combination hlen
  have hiso : ∀ z w, dist (frame V X Y (glideMap r z)) (frame V X Y (glideMap r w)) =
      dist (frame V X Y z) (frame V X Y w) := by
    intro z w
    apply dist_eq_of_sq
    rw [frame_dist_sq, frame_dist_sq]
    simp only [glideMap]
    rw [hgram]
    ring
  have hpos : 0 < volume.real (gliPiece r) := by
    rw [gliPiece_area hr]
    positivity
  obtain ⟨p, hp⟩ := frame_packing hT' (gliPiece_compact hr) (gliPiece_convex r) hpos
    (glideMap r) (glideInv r)
    (fun z ↦ by simp [glideMap, glideInv]) (fun z ↦ by simp [glideMap, glideInv]) hiso
    (fun z hz ↦ (mem_gliPiece.mp hz).1 |> mem_glideTri.mpr)
    (fun z hz ↦ by
      obtain ⟨⟨h₁, h₂, -⟩, h₄, -, -⟩ := mem_gliPiece.mp hz
      rw [mem_glideTri]
      simp only [glideMap]
      refine ⟨h₂, by linarith, ?_⟩
      have e : z.2 + (z.1 + 2 * glideK r) / r = (z.1 + r * z.2 + 2 * glideK r) / r := by
        field_simp
        ring
      rw [e, div_le_one hr0]
      linarith)
    (α := -1) (β := 1) (κ := glideK r) (by norm_num)
    (fun z hz ↦ by
      obtain ⟨-, -, h₅, -⟩ := mem_gliPiece.mp hz
      linarith)
    (fun z hz ↦ by
      obtain ⟨-, -, h₅, -⟩ := mem_gliPiece.mp hz
      simp only [glideMap]
      linarith)
  refine ⟨p, ?_⟩
  rw [hp, gliPiece_area hr, glideTri_area hr0]
  field_simp
  ring

end
end VibeMath

-- From VibeMath/Rotate.lean

/-!
# The half-angle rotation (Section 2.3)

At a vertex with sides `1` and `b ≤ 1` and angle `θ`, take coordinates along the longer side
and along the bisector, both of the longer side's length. With `D = 2 cos (θ / 2)` the triangle
is `D x + y ≥ 0, y ≥ 0, x + p y ≤ 1` where `p = (1 + b) / (D b)`, and the rotation about the
vertex by `θ / 2` composed with a translation, `(x, y) ↦ (k - y, x + D y - (1 + D) k)`, carries the
pentagon below to a copy on the other side of the line `x = k`.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

lemma gram_comm (U V : Plane) : gram U V = gram V U := by
  unfold gram
  ring

lemma gram_smul_left (c : ℝ) (U V : Plane) : gram (c • U) V = c * gram U V := by
  simp only [gram, PiLp.smul_apply, smul_eq_mul]
  ring

lemma gram_smul_right (c : ℝ) (U V : Plane) : gram U (c • V) = c * gram U V := by
  simp only [gram, PiLp.smul_apply, smul_eq_mul]
  ring

lemma gram_add_left (U V W : Plane) : gram (U + V) W = gram U W + gram V W := by
  simp only [gram, PiLp.add_apply]
  ring

lemma gram_add_right (U V W : Plane) : gram U (V + W) = gram U V + gram U W := by
  simp only [gram, PiLp.add_apply]
  ring

lemma gram_sub_left (U V W : Plane) : gram (U - V) W = gram U W - gram V W := by
  simp only [gram, PiLp.sub_apply]
  ring

lemma gram_sub_right (U V W : Plane) : gram U (V - W) = gram U V - gram U W := by
  simp only [gram, PiLp.sub_apply]
  ring

def rotN (D b : ℝ) : ℝ := (1 + b) ^ 2 + 2 * D * b
def rotK (D b : ℝ) : ℝ := D * b * (1 - b) / rotN D b
def rotP (D b : ℝ) : ℝ := (1 + b) / (D * b)
def rotM (D b : ℝ) : ℝ := D / (1 + b)
def rotL (D b : ℝ) : ℝ := 1 / rotP D b + (1 + rotM D b) * rotK D b
def rotZ (D b : ℝ) : ℝ := D * b * (1 + b) / rotN D b
def rotTop (D b : ℝ) : ℝ := D * b * (1 + b + D * b) / rotN D b

/-- The triangle `D x + y ≥ 0, y ≥ 0, x + p y ≤ 1`. -/
def rotTri (D b : ℝ) : Set XY := hp (-D) (-1) 0 ∩ hp 0 (-1) 0 ∩ hp 1 (rotP D b) 1

/-- The pentagon of the rotation, with the redundant bound `y ≤ rotTop D b`. -/
def rotPiece (D b : ℝ) : Set XY :=
  rotTri D b ∩ hp (-1) 0 (-rotK D b) ∩ hp (-1) (-D) (-((D + 1) * rotK D b)) ∩
    hp 1 (rotM D b) (rotL D b) ∩ hp 0 1 (rotTop D b)

lemma mem_rotTri {D b : ℝ} {z : XY} :
    z ∈ rotTri D b ↔ 0 ≤ D * z.1 + z.2 ∧ 0 ≤ z.2 ∧ z.1 + rotP D b * z.2 ≤ 1 := by
  simp only [rotTri, mem_inter_iff, mem_hp]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma mem_rotPiece {D b : ℝ} {z : XY} :
    z ∈ rotPiece D b ↔ (0 ≤ D * z.1 + z.2 ∧ 0 ≤ z.2 ∧ z.1 + rotP D b * z.2 ≤ 1) ∧
      rotK D b ≤ z.1 ∧ (D + 1) * rotK D b ≤ z.1 + D * z.2 ∧
      z.1 + rotM D b * z.2 ≤ rotL D b ∧ z.2 ≤ rotTop D b := by
  simp only [rotPiece, mem_inter_iff, mem_hp, mem_rotTri]
  constructor
  · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    exact ⟨h₁, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨⟨⟨h₁, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩

lemma rotTri_closed (D b : ℝ) : IsClosed (rotTri D b) :=
  ((hp_closed _ _ _).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)

lemma rotTri_convex (D b : ℝ) : Convex ℝ (rotTri D b) :=
  ((hp_convex _ _ _).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)

lemma rotPiece_closed (D b : ℝ) : IsClosed (rotPiece D b) :=
  ((((rotTri_closed D b).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)).inter
    (hp_closed _ _ _)).inter (hp_closed _ _ _)

lemma rotPiece_convex (D b : ℝ) : Convex ℝ (rotPiece D b) :=
  ((((rotTri_convex D b).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)).inter
    (hp_convex _ _ _)).inter (hp_convex _ _ _)

section facts

variable {D b : ℝ}

lemma rot_facts (hb0 : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D) (ha : D ^ 2 * b < (1 + b) ^ 2) :
    0 ≤ rotK D b ∧ rotK D b ≤ rotZ D b ∧ rotZ D b ≤ rotTop D b ∧ 0 < rotP D b ∧
    0 ≤ rotM D b ∧ rotM D b < rotP D b ∧
    (rotP D b - rotM D b) * rotZ D b = 1 - rotL D b ∧
    rotP D b * rotTop D b = 1 - rotK D b ∧
    rotL D b - (D + 1) * rotK D b = rotTop D b ∧
    rotP D b * D = 1 + rotP D b * rotM D b ∧
    rotP D b * rotL D b = 1 + rotP D b * rotK D b + rotP D b * rotM D b * rotK D b ∧
    rotM D b < D := by
  have hb' : 0 < 1 + b := by linarith
  have hN : 0 < (1 + b) ^ 2 + 2 * D * b := by positivity
  have hDb : 0 < D * b := by positivity
  unfold rotL rotK rotZ rotTop rotP rotM rotN
  refine ⟨?_, ?_, ?_, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hDb.le (by linarith)) hN.le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hDb.le) hN.le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hDb.le) hN.le
  · rw [div_lt_div_iff₀ hb' hDb]
    nlinarith
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · exact div_lt_self hD (by linarith)

end facts

section areas

variable {D b : ℝ}

lemma rotTri_box (hb0 : 0 < b) (hD : 0 < D) :
    ∀ z ∈ rotTri D b, z.1 ∈ Icc (-b) 1 ∧ z.2 ∈ Icc 0 (D * b) := by
  intro z hz
  obtain ⟨h₁, h₂, h₃⟩ := mem_rotTri.mp hz
  have hp0 : 0 < rotP D b := by unfold rotP; positivity
  have e : b * D * (z.1 + rotP D b * z.2) = b * D * z.1 + (1 + b) * z.2 := by
    unfold rotP
    field_simp
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : (0 : ℝ) ≤ b * D)
  have h₅ := mul_nonneg hb0.le h₁
  have hy : z.2 ≤ D * b := by linarith
  have h₆ := mul_nonneg hp0.le h₂
  refine ⟨⟨?_, by linarith⟩, h₂, hy⟩
  have h₇ : 0 ≤ D * (z.1 + b) := by linarith
  linarith [nonneg_of_mul_nonneg_right h₇ hD]

lemma rotTri_area (hb0 : 0 < b) (hD : 0 < D) : volume.real (rotTri D b) = D * b / 2 := by
  have hc := compact_of_box (rotTri_closed D b) (rotTri_box hb0 hD)
  have hDb : 0 < D * b := by positivity
  rw [area_one hc hDb.le (fun z hz ↦ (rotTri_box hb0 hD z hz).2) (m₁ := -(1 / (D * b)))
    (c₁ := 1)]
  · field_simp
    ring
  · intro y hy
    have key : ∀ x, -(y / D) ≤ x ↔ 0 ≤ D * x + y := by
      intro x
      have e : D * x + y = D * (x + y / D) := by
        field_simp
      rw [e, mul_nonneg_iff_of_pos_left hD]
      constructor <;> intro h <;> linarith
    have hle : -(y / D) ≤ 1 - rotP D b * y := by
      rw [key]
      have e : b * (D * (1 - rotP D b * y) + y) = D * b - y := by
        unfold rotP
        field_simp
        ring
      exact nonneg_of_mul_nonneg_right (by rw [e]; linarith [hy.2]) hb0
    rw [length_eq hle]
    · unfold rotP
      field_simp
      ring
    · intro x
      rw [mem_rotTri, key]
      simp only
      constructor
      · rintro ⟨h₁, -, h₃⟩
        exact ⟨h₁, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁, hy.1, by linarith⟩

lemma rotPiece_box (hb0 : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D) (ha : D ^ 2 * b < (1 + b) ^ 2) :
    ∀ z ∈ rotPiece D b, z.1 ∈ Icc (rotK D b) 1 ∧ z.2 ∈ Icc 0 (rotTop D b) := by
  obtain ⟨-, -, -, hp0, -⟩ := rot_facts hb0 hb1 hD ha
  intro z hz
  obtain ⟨⟨-, h₂, h₃⟩, h₄, -, -, h₇⟩ := mem_rotPiece.mp hz
  have := mul_nonneg hp0.le h₂
  exact ⟨⟨h₄, by linarith⟩, h₂, h₇⟩

lemma rotPiece_compact (hb0 : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (ha : D ^ 2 * b < (1 + b) ^ 2) : IsCompact (rotPiece D b) :=
  compact_of_box (rotPiece_closed D b) (rotPiece_box hb0 hb1 hD ha)

lemma rotPiece_area (hb0 : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D) (ha : D ^ 2 * b < (1 + b) ^ 2) :
    volume.real (rotPiece D b) = D ^ 2 * b ^ 2 / rotN D b := by
  obtain ⟨hk0, hkZ, hZT, hp0, hm0, hmp, hF8, hF9, hF10, -, -, hmD⟩ := rot_facts hb0 hb1 hD ha
  have hpm : 0 ≤ rotP D b - rotM D b := by linarith
  rw [area_three (rotPiece_compact hb0 hb1 hD ha) hk0 hkZ hZT
    (fun z hz ↦ (rotPiece_box hb0 hb1 hD ha z hz).2)
    (m₁ := D - rotM D b) (c₁ := rotL D b - (D + 1) * rotK D b)
    (m₂ := -rotM D b) (c₂ := rotL D b - rotK D b) (m₃ := -rotP D b) (c₃ := 1 - rotK D b)]
  · have hb' : 0 < 1 + b := by linarith
    have hN : 0 < (1 + b) ^ 2 + 2 * D * b := by positivity
    unfold rotL rotK rotZ rotTop rotP rotM rotN
    field_simp
    ring
  · intro y hy
    have h₁ := mul_nonneg (sub_nonneg.mpr hmD.le) hy.1
    have h₂ := mul_nonneg hD.le (sub_nonneg.mpr hy.2)
    have h₃ := mul_le_mul_of_nonneg_left (hy.2.trans hkZ) hpm
    rw [length_eq (lo := (D + 1) * rotK D b - D * y) (hi := rotL D b - rotM D b * y)
      (by linarith)]
    · ring
    · intro x
      rw [mem_rotPiece]
      simp only
      constructor
      · rintro ⟨-, -, h₅, h₆, -⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h₅, h₆⟩
        have hxk : rotK D b ≤ x := by linarith
        have h₇ := mul_nonneg hD.le (hk0.trans hxk)
        exact ⟨⟨by linarith [hy.1], hy.1, by linarith⟩, hxk, by linarith, by linarith,
          hy.2.trans (hkZ.trans hZT)⟩
  · intro y hy
    have h₁ := mul_le_mul_of_nonneg_left hy.2 hm0
    have h₂ := mul_le_mul_of_nonneg_left hZT hp0.le
    have h₃ := mul_le_mul_of_nonneg_left hy.2 hpm
    have h₄ := mul_le_mul_of_nonneg_left hy.1 hD.le
    have hy0 : 0 ≤ y := hk0.trans hy.1
    rw [length_eq (lo := rotK D b) (hi := rotL D b - rotM D b * y) (by linarith)]
    · ring
    · intro x
      rw [mem_rotPiece]
      simp only
      constructor
      · rintro ⟨-, h₅, -, h₆, -⟩
        exact ⟨h₅, by linarith⟩
      · rintro ⟨h₅, h₆⟩
        have h₇ := mul_nonneg hD.le (hk0.trans h₅)
        exact ⟨⟨by linarith, hy0, by linarith⟩, h₅, by linarith, by linarith, hy.2.trans hZT⟩
  · intro y hy
    have h₁ := mul_le_mul_of_nonneg_left hy.2 hp0.le
    have h₂ := mul_le_mul_of_nonneg_left hy.1 hpm
    have h₄ := mul_le_mul_of_nonneg_left (hkZ.trans hy.1) hD.le
    have hy0 : 0 ≤ y := hk0.trans (hkZ.trans hy.1)
    rw [length_eq (lo := rotK D b) (hi := 1 - rotP D b * y) (by linarith)]
    · ring
    · intro x
      rw [mem_rotPiece]
      simp only
      constructor
      · rintro ⟨⟨-, -, h₃⟩, h₅, -⟩
        exact ⟨h₅, by linarith⟩
      · rintro ⟨h₅, h₆⟩
        have h₇ := mul_nonneg hD.le (hk0.trans h₅)
        exact ⟨⟨by linarith, hy0, by linarith⟩, h₅, by linarith, by linarith, hy.2⟩

end areas

/-- The rotation in coordinates. -/
def rotMap (D b : ℝ) (z : XY) : XY := (rotK D b - z.2, z.1 + D * z.2 - (1 + D) * rotK D b)

def rotInv (D b : ℝ) (z : XY) : XY := (z.2 + D * z.1 + rotK D b, rotK D b - z.1)

/-- The half-angle rotation at a vertex `V` with sides `X` and `b • W`, where `|W| = |X|`,
`b ≤ 1` and `D |X| = |X + W|`. -/
theorem rotation_packing {T : Triangle} {V X W : Plane} {D b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hD : 0 < D) (ha : D ^ 2 * b < (1 + b) ^ 2)
    (hT : T.closedInterior = frame V X (b • W) '' wedge)
    (hWW : gram W W = gram X X) (hDX : D ^ 2 * gram X X = gram (X + W) (X + W)) :
    ∃ p : Packing T, coverage p = 4 * D * b / ((1 + b) ^ 2 + 2 * D * b) := by
  obtain ⟨hk0, -, -, hp0, -, -, -, -, -, hF12, hF13, -⟩ := rot_facts hb0 hb1 hD ha
  have hDb : 0 < D * b := by positivity
  set Y : Plane := D⁻¹ • (X + W) with hY
  have hT' : T.closedInterior = frame V X Y '' rotTri D b := by
    rw [hT]
    apply frame_image_eq (fun z ↦ (z.1 - b * z.2, D * b * z.2))
      (fun w ↦ (w.1 + w.2 / D, w.2 / (D * b)))
    · intro z
      ext i
      simp only [frame, hY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    · intro w
      ext
      · simp only
        field_simp
        ring
      · simp only
        field_simp
    · intro z
      rw [mem_rotTri]
      simp only [wedge, mem_ofPred_eq]
      have e₁ : D * (z.1 - b * z.2) + D * b * z.2 = D * z.1 := by ring
      have e₂ : z.1 - b * z.2 + rotP D b * (D * b * z.2) = z.1 + z.2 := by
        unfold rotP
        field_simp
        ring
      rw [e₁, e₂]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨mul_nonneg hD.le h₁, mul_nonneg hDb.le h₂, h₃⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨nonneg_of_mul_nonneg_right h₁ hD, nonneg_of_mul_nonneg_right h₂ hDb, h₃⟩
  have hYY : gram Y Y = gram X X := by
    rw [hY, gram_smul_left, gram_smul_right, ← hDX]
    field_simp
  have hXW : 2 * gram X W = (D ^ 2 - 2) * gram X X := by
    rw [gram_add_left, gram_add_right, gram_add_right, gram_comm W X, hWW] at hDX
    linarith
  have hXY : gram X Y = D * gram X X / 2 := by
    rw [hY, gram_smul_right, gram_add_right]
    have e : gram X W = (D ^ 2 - 2) * gram X X / 2 := by linarith
    rw [e]
    field_simp
    ring
  have hiso : ∀ z w, dist (frame V X Y (rotMap D b z)) (frame V X Y (rotMap D b w)) =
      dist (frame V X Y z) (frame V X Y w) := by
    intro z w
    apply dist_eq_of_sq
    rw [frame_dist_sq, frame_dist_sq, hYY, hXY]
    simp only [rotMap]
    ring
  have hpos : 0 < volume.real (rotPiece D b) := by
    rw [rotPiece_area hb0 hb1 hD ha]
    unfold rotN
    positivity
  obtain ⟨p, hp⟩ := frame_packing hT' (rotPiece_compact hb0 hb1 hD ha) (rotPiece_convex D b)
    hpos (rotMap D b) (rotInv D b)
    (fun z ↦ by ext <;> simp only [rotMap, rotInv] <;> ring)
    (fun z ↦ by ext <;> simp only [rotMap, rotInv] <;> ring)
    hiso
    (fun z hz ↦ mem_rotTri.mpr (mem_rotPiece.mp hz).1)
    (fun z hz ↦ by
      obtain ⟨⟨-, h₂, -⟩, h₄, h₅, h₆, -⟩ := mem_rotPiece.mp hz
      rw [mem_rotTri]
      simp only [rotMap]
      refine ⟨by linarith, by linarith, ?_⟩
      have e : rotK D b - z.2 + rotP D b * (z.1 + D * z.2 - (1 + D) * rotK D b) =
          1 - rotP D b * (rotL D b - rotM D b * z.2 - z.1) := by
        linear_combination (z.2 - rotK D b) * hF12 + hF13
      rw [e]
      have := mul_nonneg hp0.le (show 0 ≤ rotL D b - rotM D b * z.2 - z.1 by linarith)
      linarith)
    (α := -1) (β := 0) (κ := -rotK D b) (by norm_num)
    (fun z hz ↦ by
      obtain ⟨-, h₄, -⟩ := mem_rotPiece.mp hz
      linarith)
    (fun z hz ↦ by
      obtain ⟨⟨-, h₂, -⟩, -⟩ := mem_rotPiece.mp hz
      simp only [rotMap]
      linarith)
  refine ⟨p, ?_⟩
  rw [hp, rotPiece_area hb0 hb1 hD ha, rotTri_area hb0 hD]
  unfold rotN
  field_simp
  ring

end
end VibeMath

-- From VibeMath/Reflect.lean

/-!
# The perpendicular reflection (Section 2.1)

In coordinates along the longest side and the altitude, the triangle is the tent
`0 ≤ y ≤ 1, t y ≤ x ≤ 1 - (1 - t) y` with `0 ≤ t ≤ 1 / 2`. With `c = 2 / (3 - 2 t)` the
quadrilateral `y ≥ 0, x ≥ t y, x ≥ c - 1 + (1 - t) y, x ≤ c / 2` has area `c / 4`, and it and
its mirror image in the line `x = c / 2` lie in the triangle. Together they cover the
fraction `c` of it.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

/-- Area of a region whose section length is affine on two consecutive ranges. -/
lemma area_two {q : Set XY} (hq : IsCompact q) {y₀ y₁ y₂ : ℝ}
    (h₀ : y₀ ≤ y₁) (h₁ : y₁ ≤ y₂) (hy : ∀ z ∈ q, z.2 ∈ Icc y₀ y₂)
    {m₁ c₁ m₂ c₂ : ℝ}
    (s₁ : ∀ y ∈ Icc y₀ y₁, lengthAt (Prod.swap ⁻¹' q) y = m₁ * y + c₁)
    (s₂ : ∀ y ∈ Icc y₁ y₂, lengthAt (Prod.swap ⁻¹' q) y = m₂ * y + c₂) :
    volume.real q = (m₁ * ((y₁ ^ 2 - y₀ ^ 2) / 2) + (y₁ - y₀) * c₁) +
      (m₂ * ((y₂ ^ 2 - y₁ ^ 2) / 2) + (y₂ - y₁) * c₂) := by
  rw [horizontal_area hq (h₀.trans h₁) hy]
  have hint := (section_integral (swap_compact hq)).1
  have hi (a b : ℝ) : IntervalIntegrable (lengthAt (Prod.swap ⁻¹' q)) volume a b :=
    hint.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi y₀ y₁) (hi y₁ y₂),
    piece_integral h₀ s₁, piece_integral h₁ s₂]

lemma mem_tent {t : ℝ} {z : XY} :
    z ∈ tent t ↔ (0 ≤ z.2 ∧ z.2 ≤ 1) ∧ t * z.2 ≤ z.1 ∧ z.1 ≤ 1 - (1 - t) * z.2 :=
  Iff.rfl

def refC (t : ℝ) : ℝ := 2 / (3 - 2 * t)

/-- The quadrilateral of the reflection, with the redundant bound `y ≤ refC t`. -/
def refPiece (t : ℝ) : Set XY :=
  hp 0 (-1) 0 ∩ hp (-1) t 0 ∩ hp (-1) (1 - t) (1 - refC t) ∩ hp 1 0 (refC t / 2) ∩
    hp 0 1 (refC t)

lemma mem_refPiece {t : ℝ} {z : XY} :
    z ∈ refPiece t ↔ 0 ≤ z.2 ∧ t * z.2 ≤ z.1 ∧ refC t - 1 + (1 - t) * z.2 ≤ z.1 ∧
      z.1 ≤ refC t / 2 ∧ z.2 ≤ refC t := by
  simp only [refPiece, mem_inter_iff, mem_hp]
  constructor
  · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩

lemma refPiece_closed (t : ℝ) : IsClosed (refPiece t) :=
  ((((hp_closed _ _ _).inter (hp_closed _ _ _)).inter (hp_closed _ _ _)).inter
    (hp_closed _ _ _)).inter (hp_closed _ _ _)

lemma refPiece_convex (t : ℝ) : Convex ℝ (refPiece t) :=
  ((((hp_convex _ _ _).inter (hp_convex _ _ _)).inter (hp_convex _ _ _)).inter
    (hp_convex _ _ _)).inter (hp_convex _ _ _)

section facts

variable {t : ℝ}

lemma ref_facts (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    0 < refC t ∧ refC t ≤ 1 ∧ refC t * (3 - 2 * t) = 2 := by
  have h3 : 0 < 3 - 2 * t := by linarith
  unfold refC
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one h3]
    linarith
  · field_simp

lemma refPiece_box (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    ∀ z ∈ refPiece t, z.1 ∈ Icc (0 : ℝ) (refC t / 2) ∧ z.2 ∈ Icc 0 (refC t) := by
  intro z hz
  obtain ⟨h₁, h₂, -, h₄, h₅⟩ := mem_refPiece.mp hz
  have := mul_nonneg ht0 h₁
  exact ⟨⟨by linarith, h₄⟩, h₁, h₅⟩

lemma refPiece_compact (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : IsCompact (refPiece t) :=
  compact_of_box (refPiece_closed t) (refPiece_box ht0 ht)

lemma refPiece_area (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    volume.real (refPiece t) = refC t / 4 := by
  obtain ⟨hc0, hc1, hc⟩ := ref_facts ht0 ht
  have h2t : 0 ≤ 1 - 2 * t := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  rw [area_two (refPiece_compact ht0 ht) (by linarith : (0 : ℝ) ≤ refC t / 2)
    (by linarith : refC t / 2 ≤ refC t) (fun z hz ↦ (refPiece_box ht0 ht z hz).2)
    (m₁ := -t) (c₁ := refC t / 2) (m₂ := -(1 - t)) (c₂ := 1 - refC t / 2)]
  · linear_combination (-(refC t) / 8) * hc
  · intro y hy
    have h₁ := mul_le_mul_of_nonneg_left hy.2 h2t
    have h₂ := mul_le_mul_of_nonneg_left hy.2 ht0
    have h₃ := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ refC t / 2)
    rw [length_eq (lo := t * y) (hi := refC t / 2) (by linarith)]
    · ring
    · intro x
      rw [mem_refPiece]
      simp only
      constructor
      · rintro ⟨-, h₅, -, h₇, -⟩
        exact ⟨h₅, h₇⟩
      · rintro ⟨h₅, h₆⟩
        exact ⟨hy.1, h₅, by linarith, h₆, by linarith [hy.2]⟩
  · intro y hy
    have h₁ := mul_le_mul_of_nonneg_left hy.1 h2t
    have h₂ := mul_le_mul_of_nonneg_left hy.2 h1t
    rw [length_eq (lo := refC t - 1 + (1 - t) * y) (hi := refC t / 2) (by linarith)]
    · ring
    · intro x
      rw [mem_refPiece]
      simp only
      constructor
      · rintro ⟨-, -, h₅, h₆, -⟩
        exact ⟨h₅, h₆⟩
      · rintro ⟨h₅, h₆⟩
        exact ⟨by linarith [hy.1], by linarith, h₅, h₆, hy.2⟩

end facts

/-- The reflection in the perpendicular `x = c / 2` of the longest side, in a frame whose
axes are orthogonal. -/
theorem reflection_packing {T : Triangle} {o X Y : Plane} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 2) (hT : T.closedInterior = frame o X Y '' tent t) (hXY : gram X Y = 0) :
    ∃ p : Packing T, coverage p = 2 / (3 - 2 * t) := by
  obtain ⟨hc0, hc1, hc⟩ := ref_facts ht0 ht
  have h3 : 0 < 3 - 2 * t := by linarith
  have hiso : ∀ z w, dist (frame o X Y (mirror (refC t) z))
      (frame o X Y (mirror (refC t) w)) = dist (frame o X Y z) (frame o X Y w) := by
    intro z w
    apply dist_eq_of_sq
    rw [frame_dist_sq, frame_dist_sq, hXY]
    simp only [mirror]
    ring
  have hpos : 0 < volume.real (refPiece t) := by
    rw [refPiece_area ht0 ht]
    positivity
  obtain ⟨p, hp⟩ := frame_packing hT (refPiece_compact ht0 ht) (refPiece_convex t) hpos
    (mirror (refC t)) (mirror (refC t))
    (fun z ↦ by simp [mirror]) (fun z ↦ by simp [mirror]) hiso
    (fun z hz ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mem_refPiece.mp hz
      rw [mem_tent]
      exact ⟨⟨h₁, by linarith⟩, h₂, by linarith⟩)
    (fun z hz ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mem_refPiece.mp hz
      rw [mem_tent]
      simp only [mirror]
      exact ⟨⟨h₁, by linarith⟩, by linarith, by linarith⟩)
    (α := 1) (β := 0) (κ := refC t / 2) (by norm_num)
    (fun z hz ↦ by
      obtain ⟨-, -, -, h₄, -⟩ := mem_refPiece.mp hz
      linarith)
    (fun z hz ↦ by
      obtain ⟨-, -, -, h₄, -⟩ := mem_refPiece.mp hz
      simp only [mirror]
      linarith)
  refine ⟨p, ?_⟩
  rw [hp, refPiece_area ht0 ht, area_tent ⟨ht0, by linarith⟩]
  unfold refC
  field_simp
  ring

end
end VibeMath

-- From VibeMath/Strict.lean

/-!
# Every triangle beats the cutoff, and the disproof

Label the triangle so that `|CA| ≤ |CB| ≤ |AB|`, scale `|AB|` to `1`, and put `C = (x, h)`
over the base. Theorem `strict_lower` says one of the four packings (the reflection, the
glides at `B` and `C`, and the rotation at `B`) beats `cutoff`. With the thin-triangle bound
this rules out a worst triangle.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

lemma gram_dist (U V : Plane) : gram (U - V) (U - V) = dist U V ^ 2 := by
  rw [plane_dist_sq]
  simp only [gram, PiLp.sub_apply]
  ring

lemma gram_self_nonneg (U : Plane) : 0 ≤ gram U U := by
  unfold gram
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma lagrange (U V : Plane) : gram U U * gram V V = gram U V ^ 2 + cross U V ^ 2 := by
  unfold gram cross
  ring

/-- Relabel the vertices so that `|CA| ≤ |CB| ≤ |AB|`. -/
lemma normalize (T : Triangle) : ∃ A B C : Plane,
    T.closedInterior = frame A (B - A) (C - A) '' wedge ∧
    dist C A ≤ dist C B ∧ dist C B ≤ dist B A := by
  have r₀ : T.closedInterior =
      frame (T.points 0) (T.points 1 - T.points 0) (T.points 2 - T.points 0) '' wedge :=
    triangle_image T
  have r₁ := r₀.trans (wedge_cycle _ _ _)
  have r₂ := r₁.trans (wedge_cycle _ _ _)
  have r₃ := r₀.trans (wedge_swap _ _ _)
  have r₄ := r₁.trans (wedge_swap _ _ _)
  have r₅ := r₂.trans (wedge_swap _ _ _)
  have e₁ := dist_comm (T.points 0) (T.points 1)
  have e₂ := dist_comm (T.points 0) (T.points 2)
  have e₃ := dist_comm (T.points 1) (T.points 2)
  rcases le_total (dist (T.points 0) (T.points 1)) (dist (T.points 0) (T.points 2))
    with h1 | h1 <;>
  rcases le_total (dist (T.points 0) (T.points 2)) (dist (T.points 1) (T.points 2))
    with h2 | h2 <;>
  rcases le_total (dist (T.points 0) (T.points 1)) (dist (T.points 1) (T.points 2))
    with h3 | h3
  · exact ⟨_, _, _, r₁, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₁, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₃, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₂, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₅, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₀, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₄, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₄, by linarith, by linarith⟩

/-- Every triangle has a packing covering more than `cutoff`. -/
theorem strict (T : Triangle) : ∃ p : Packing T, cutoff < coverage p := by
  obtain ⟨A, B, C, hT, hCA, hCB⟩ := normalize T
  have hq : cross (B - A) (C - A) ≠ 0 := by
    have h := jac_pos_of_image hT
    rw [jac_eq] at h
    exact abs_pos.mp h
  obtain ⟨G, hG⟩ : ∃ g, gram (B - A) (B - A) = g := ⟨_, rfl⟩
  obtain ⟨gA, hgA⟩ : ∃ g, gram (C - A) (C - A) = g := ⟨_, rfl⟩
  obtain ⟨gB, hgB⟩ : ∃ g, gram (C - B) (C - B) = g := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ g, gram (C - A) (B - A) = g := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ g, cross (B - A) (C - A) = g := ⟨_, rfl⟩
  rw [hq'] at hq
  have hL : G * gA = pr ^ 2 + q ^ 2 := by
    rw [← hG, ← hgA, ← hpr, ← hq', lagrange, gram_comm (B - A) (C - A)]
  have hBA : gB = gA - 2 * pr + G := by
    rw [← hG, ← hgA, ← hgB, ← hpr]
    simp only [gram, PiLp.sub_apply]
    ring
  have hGG : gram (A - B) (A - B) = G := by
    rw [← hG]
    simp only [gram, PiLp.sub_apply]
    ring
  have hAB : gram (A - B) (C - B) = G - pr := by
    rw [← hG, ← hpr]
    simp only [gram, PiLp.sub_apply]
    ring
  have hBC : gram (B - C) (B - C) = gB := by
    rw [← hgB]
    simp only [gram, PiLp.sub_apply]
    ring
  have hAC : gram (A - C) (A - C) = gA := by
    rw [← hgA]
    simp only [gram, PiLp.sub_apply]
    ring
  have hG0 : 0 ≤ G := hG ▸ gram_self_nonneg _
  have hgA0 : 0 ≤ gA := hgA ▸ gram_self_nonneg _
  have hq2 : 0 < q ^ 2 := lt_of_le_of_ne (sq_nonneg q) (Ne.symm (pow_ne_zero 2 hq))
  have hpos : 0 < G * gA := by
    rw [hL]
    linarith [sq_nonneg pr]
  have hGp : 0 < G := pos_of_mul_pos_left hpos hgA0
  have hgAp : 0 < gA := pos_of_mul_pos_right hpos hG0
  have hAB' : gA ≤ gB := by
    rw [← hgA, ← hgB, gram_dist, gram_dist]
    exact pow_le_pow_left₀ dist_nonneg hCA 2
  have hBB' : gB ≤ G := by
    rw [← hG, ← hgB, gram_dist, gram_dist]
    exact pow_le_pow_left₀ dist_nonneg hCB 2
  -- the shape parameters
  obtain ⟨x, hx⟩ : ∃ x, x = pr / G := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = |q| / G := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (gA / G) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (gB / G) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = gA / G := by
    rw [ha]
    exact Real.sq_sqrt (div_nonneg hgA0 hG0)
  have hb2 : b ^ 2 = gB / G := by
    rw [hb]
    exact Real.sq_sqrt (div_nonneg (hgA0.trans hAB') hG0)
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.sqrt_pos.mpr (div_pos hgAp hGp)
  have hab : a ≤ b := by
    rw [ha, hb]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hAB' hG0)
  have hb1 : b ≤ 1 := by
    rw [hb, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hGp).mpr hBB')
  have hb0 : 0 < b := ha0.trans_le hab
  have hgA' : gA = a ^ 2 * G := by
    rw [ha2]
    field_simp
  have hgB' : gB = b ^ 2 * G := by
    rw [hb2]
    field_simp
  have hxh : x ^ 2 + h ^ 2 = gA / G := by
    rw [hx, hh, div_pow, div_pow, sq_abs, ← add_div, ← hL,
      div_eq_div_iff (by positivity) hGp.ne']
    ring
  have hA : a ^ 2 = x ^ 2 + h ^ 2 := ha2.trans hxh.symm
  have hB : b ^ 2 = (1 - x) ^ 2 + h ^ 2 := by
    have e : (1 - x) ^ 2 + h ^ 2 = 1 - 2 * x + (x ^ 2 + h ^ 2) := by ring
    rw [e, hxh, hb2, hx, hBA]
    field_simp
    ring
  have hx' : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hGp]
    linarith
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg (by linarith) hG0
  have hh0 : 0 < h := by
    rw [hh]
    exact div_pos (abs_pos.mpr hq) hGp
  -- the rotation parameter `D = 2 cos (B / 2)`
  have hDb : 0 < (1 + b) ^ 2 - a ^ 2 := by
    have e : (1 + b) ^ 2 - a ^ 2 = (1 + b - a) * (1 + b + a) := by ring
    rw [e]
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨D, hD⟩ : ∃ D, D = Real.sqrt (((1 + b) ^ 2 - a ^ 2) / b) := ⟨_, rfl⟩
  have hD2 : D ^ 2 = ((1 + b) ^ 2 - a ^ 2) / b := by
    rw [hD]
    exact Real.sq_sqrt (div_nonneg hDb.le hb0.le)
  have hD0 : 0 < D := by
    rw [hD]
    exact Real.sqrt_pos.mpr (div_pos hDb hb0)
  obtain ⟨z, hz⟩ : ∃ z, z = D * b / (1 + b) ^ 2 := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by
    rw [hz]
    positivity
  have hz2 : z ^ 2 * (1 + b) ^ 4 = b * ((1 + b) ^ 2 - a ^ 2) := by
    rw [hz, div_pow, mul_pow, hD2]
    field_simp
  rcases strict_lower a b x h z ha0 hab hx' hh0 hA hB hz0 hz2 with h1 | h1 | h1 | h1
  · -- the reflection in a perpendicular of `AB`
    have e : x • (B - A) + ((C - A) - x • (B - A)) = C - A := by abel
    obtain ⟨p, hp⟩ := reflection_packing (o := A) (X := B - A) (Y := (C - A) - x • (B - A))
      hx0 hx' (by rw [hT, ← tent_frame, e]) (by
        rw [gram_sub_right, gram_smul_right, gram_comm (B - A) (C - A), hpr, hG, hx,
          div_mul_cancel₀ pr hGp.ne', sub_self])
    exact ⟨p, by rw [hp]; exact h1⟩
  · -- the glide at `B`
    obtain ⟨p, hp⟩ := glide_packing (V := B) (P := C) (Q := A) (r := 1 / b)
      (one_le_one_div hb0 hb1) (hT.trans (wedge_cycle A B C)) (by
        rw [hGG, hgB, hgB']
        field_simp)
    refine ⟨p, ?_⟩
    rw [hp]
    convert h1 using 1
    field_simp
  · -- the glide at `C`
    obtain ⟨p, hp⟩ := glide_packing (V := C) (P := A) (Q := B) (r := b / a)
      ((one_le_div ha0).mpr hab) (hT.trans ((wedge_cycle A B C).trans (wedge_cycle B C A)))
      (by
        rw [hBC, hAC, hgB', hgA']
        field_simp)
    refine ⟨p, ?_⟩
    rw [hp]
    convert h1 using 1
    field_simp
  · -- the rotation at `B`
    obtain ⟨W, hW⟩ : ∃ W : Plane, W = b⁻¹ • (C - B) := ⟨_, rfl⟩
    have hbW : b • W = C - B := by
      rw [hW, smul_inv_smul₀ hb0.ne']
    have hWW : gram W W = gram (A - B) (A - B) := by
      rw [hW, gram_smul_left, gram_smul_right, hGG, hgB, hgB']
      field_simp
    have key : (1 + b) ^ 2 * G - a ^ 2 * G = 2 * b * G + 2 * (G - pr) := by
      linear_combination hBA - hgB' + hgA'
    have hDX : D ^ 2 * gram (A - B) (A - B) = gram ((A - B) + W) ((A - B) + W) := by
      rw [gram_add_left, gram_add_right, gram_add_right, gram_comm W (A - B), hWW, hGG, hW,
        gram_smul_right, hAB, hD2]
      field_simp
      linear_combination key
    have ha4 : D ^ 2 * b < (1 + b) ^ 2 := by
      rw [hD2, div_mul_cancel₀ _ hb0.ne']
      have := pow_pos ha0 2
      linarith
    obtain ⟨p, hp⟩ := rotation_packing (V := B) (X := A - B) (W := W) hb0 hb1 hD0 ha4
      (by rw [hbW]; exact hT.trans ((wedge_cycle A B C).trans (wedge_swap B C A))) hWW hDX
    refine ⟨p, ?_⟩
    rw [hp]
    convert h1 using 1
    rw [hz]
    field_simp

/-- There is no worst triangle. -/
theorem disproof : ¬ ∃ (best : (T : Triangle) → Packing T) (worst : Triangle),
    (∀ (T : Triangle) (p : Packing T), coverage p ≤ coverage (best T)) ∧
    (∀ T : Triangle, coverage (best worst) ≤ coverage (best T)) :=
  no_worst_of_bounds (fun p ↦ coverage p) strict thin

end
end VibeMath

-- From VibeMath/Algebraic/Signs.lean

/-!
# Sign tests and finite sampling in one real variable

A test includes the zero case. The window is closed. We retain every cut
and a midpoint for each gap, so samples include isolated solutions.
-/

namespace VibeMath.Algebraic
noncomputable section
open Polynomial Set

def Same (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

namespace Same
variable {a b c d : ℝ}

theorem refl (a : ℝ) : Same a a := ⟨Iff.rfl, Iff.rfl⟩
theorem symm (h : Same a b) : Same b a := ⟨h.1.symm, h.2.symm⟩
theorem trans (h : Same a b) (k : Same b c) : Same a c := ⟨h.1.trans k.1, h.2.trans k.2⟩
theorem zero (h : Same a b) : a = 0 ↔ b = 0 := by unfold Same at h; grind
theorem nonneg (h : Same a b) : 0 ≤ a ↔ 0 ≤ b := by unfold Same at h; grind
theorem neg (h : Same a b) : Same (-a) (-b) := by unfold Same at *; grind

theorem mul (h : Same a b) (k : Same c d) : Same (a * c) (b * d) := by
  simp only [Same, mul_pos_iff, mul_neg_iff] at *
  tauto

theorem cancel_left (h : Same a b) (ha : a ≠ 0) (k : Same (a * c) (b * d)) : Same c d := by
  simp only [Same, mul_pos_iff, mul_neg_iff] at *
  grind

theorem div_pos_right (a : ℝ) (hb : 0 < b) : Same (a / b) a := by
  exact ⟨div_pos_iff_of_pos_right hb, by simp [div_lt_iff₀ hb]⟩

end Same

/-- Evaluate the coefficient ring first, then the new indeterminate. -/
def extend {R : Type*} [CommRing R] (φ : R →+* ℝ) (x : ℝ) : R[X] →+* ℝ :=
  eval₂RingHom φ x

variable {R : Type*} [CommRing R] {φ ψ : R →+* ℝ}

@[simp] theorem extend_C (φ : R →+* ℝ) (x : ℝ) (a : R) : extend φ x (C a) = φ a := by
  simp [extend]

@[simp] theorem extend_X (φ : R →+* ℝ) (x : ℝ) : extend φ x X = x := by simp [extend]

theorem extend_eval (φ : R →+* ℝ) (x : ℝ) (p : R[X]) :
    extend φ x p = (p.map φ).eval x := (eval_map _ _).symm

def Agree (S : Finset R) (φ ψ : R →+* ℝ) : Prop := ∀ p ∈ S, Same (φ p) (ψ p)

namespace Agree
variable {S U : Finset R}

theorem mono (h : Agree S φ ψ) (hu : U ⊆ S) : Agree U φ ψ :=
  fun _ hp ↦ h _ (hu hp)

theorem left [DecidableEq R] (h : Agree (S ∪ U) φ ψ) : Agree S φ ψ :=
  h.mono Finset.subset_union_left

theorem right [DecidableEq R] (h : Agree (S ∪ U) φ ψ) : Agree U φ ψ :=
  h.mono Finset.subset_union_right

theorem symm (h : Agree S φ ψ) : Agree S ψ φ := fun _ hp ↦ (h _ hp).symm

theorem trans {χ : R →+* ℝ} (h : Agree S φ ψ) (k : Agree S ψ χ) : Agree S φ χ :=
  fun _ hp ↦ (h _ hp).trans (k _ hp)

end Agree

/-- All nontrivial real roots of the specialized polynomials. Zero polynomials add no cuts. -/
def rootsOf (φ : R →+* ℝ) (G : Finset R[X]) : Finset ℝ :=
  G.biUnion fun p ↦ (p.map φ).roots.toFinset

theorem mem_rootsOf {G : Finset R[X]} {x : ℝ} :
    x ∈ rootsOf φ G ↔ ∃ p ∈ G, p.map φ ≠ 0 ∧ (p.map φ).eval x = 0 := by
  simp only [rootsOf, Finset.mem_biUnion, Multiset.mem_toFinset]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ by
    by_cases hp : p.map φ = 0
    · simp [hp]
    · simp [mem_roots hp, hp, IsRoot]

/-- No change of sign is possible inside an interval missing all nontrivial roots. -/
theorem no_cut {G : Finset R[X]} {l r : ℝ}
    (h : ∀ z ∈ Ioo l r, z ∉ rootsOf φ G) {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    Agree G (extend φ x) (extend φ y) := by
  intro p hp
  rw [extend_eval, extend_eval]
  by_cases he : p.map φ = 0
  · simp [he, Same]
  have hn (z) (hz : z ∈ Ioo l r) : (p.map φ).eval z ≠ 0 :=
    fun hz0 ↦ h z hz (mem_rootsOf.mpr ⟨p, hp, he, hz0⟩)
  have one_way (a b : ℝ) (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (hab : a ≤ b) :
      Same ((p.map φ).eval a) ((p.map φ).eval b) := by
    have hsub : Icc a b ⊆ Ioo l r := Icc_subset_Ioo ha.1 hb.2
    have hne : 0 ∉ (fun z ↦ (p.map φ).eval z) '' Icc a b := by
      rintro ⟨z, hz, hz0⟩
      exact hn z (hsub hz) hz0
    have h₁ := mt (@intermediate_value_Icc ℝ _ _ _ _ ℝ _ _ _ a b hab _
      (p.map φ).continuous.continuousOn 0) hne
    have h₂ := mt (@intermediate_value_Icc' ℝ _ _ _ _ ℝ _ _ _ a b hab _
      (p.map φ).continuous.continuousOn 0) hne
    simp only [mem_Icc, Same] at *
    grind
  rcases le_total x y with hxy|hyx
  · exact one_way x y hx hy hxy
  · exact (one_way y x hy hx hyx).symm

abbrev window := Icc (-1 : ℝ) 1

def cuts (φ : R →+* ℝ) (G : Finset R[X]) : Finset ℝ :=
  insert (-1) (insert 1 (rootsOf φ G))

/-- Find adjacent cuts surrounding a point in the window. -/
theorem gap {S : Finset ℝ} (hL : -1 ∈ S) (hR : 1 ∈ S) {x : ℝ} (hx : x ∈ window)
    (h : x ∉ S) : ∃ l ∈ S, ∃ r ∈ S, -1 ≤ l ∧ r ≤ 1 ∧ x ∈ Ioo l r ∧
      ∀ z ∈ Ioo l r, z ∉ S := by
  have hxl : -1 < x := lt_of_le_of_ne hx.1 (fun e ↦ h (e ▸ hL))
  have hxr : x < 1 := lt_of_le_of_ne hx.2 (fun e ↦ h (e.symm ▸ hR))
  obtain ⟨l, hl, hl'⟩ := Finset.exists_max_image (S.filter (· < x)) id
    ⟨_, Finset.mem_filter.mpr ⟨hL, hxl⟩⟩
  obtain ⟨r, hr, hr'⟩ := Finset.exists_min_image (S.filter (x < ·)) id
    ⟨_, Finset.mem_filter.mpr ⟨hR, hxr⟩⟩
  simp only [Finset.mem_filter, id_eq] at hl hr hl' hr'
  refine ⟨l, hl.1, r, hr.1, hl' _ ⟨hL, hxl⟩, hr' _ ⟨hR, hxr⟩, ⟨hl.2, hr.2⟩, ?_⟩
  intro z hz hs
  rcases lt_trichotomy z x with ha|rfl|ha
  · exact hz.1.not_ge (hl' z ⟨hs, ha⟩)
  · exact h hs
  · exact hz.2.not_ge (hr' z ⟨hs, ha⟩)

def samples (φ : R →+* ℝ) (G : Finset R[X]) : Finset ℝ :=
  let S := cuts φ G
  (S ∪ (S ×ˢ S).image (fun z ↦ (z.1 + z.2) / 2)).filter (· ∈ window)

theorem sample_mem {G : Finset R[X]} {x : ℝ} (hx : x ∈ samples φ G) : x ∈ window :=
  (Finset.mem_filter.mp hx).2

theorem sample_agrees (φ : R →+* ℝ) (G : Finset R[X]) {x : ℝ} (hx : x ∈ window) :
    ∃ y ∈ samples φ G, Agree G (extend φ x) (extend φ y) := by
  by_cases h : x ∈ cuts φ G
  · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h, hx⟩, fun _ _ ↦ .refl _⟩
  obtain ⟨l, hl, r, hr, hL, hR, hx', he⟩ := gap (by simp [cuts]) (by simp [cuts]) hx h
  have hlr := hx'.1.trans hx'.2
  have hm : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
  refine ⟨(l + r) / 2, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, ?_⟩, no_cut ?_ hx' hm⟩
  · exact Finset.mem_image.mpr ⟨(l, r), Finset.mem_product.mpr ⟨hl, hr⟩, rfl⟩
  · exact ⟨hL.trans hm.1.le, hm.2.le.trans hR⟩
  · exact fun z hz hroot ↦ he z hz (by simp [cuts, hroot])

end
end VibeMath.Algebraic

-- From VibeMath/Algebraic/Intervals.lean

/-!
# Matching a root inside a gap

Inside an interval with constant derivative sign, a new polynomial has at most
one root unless it is constant. A change of parameter within that interval
matches the new roots without disturbing signs of the earlier polynomials.
-/

namespace VibeMath.Algebraic
noncomputable section
open Set

private def intervalIso {l r : ℝ} (h : l < r) : ℝ ≃o Ioo l r := by
  let a := (r - l) / 2
  let b := (r + l) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hl : l = a * (-1) + b := by dsimp [a, b]; ring
  have hr : r = a * 1 + b := by dsimp [a, b]; ring
  let f : Ioo (-1 : ℝ) 1 → Ioo l r := fun x ↦
    ⟨a * x.val + b, by
      rw [mem_Ioo, hl, hr]
      exact ⟨add_lt_add_left (mul_lt_mul_of_pos_left x.property.1 ha) _,
        add_lt_add_left (mul_lt_mul_of_pos_left x.property.2 ha) _⟩⟩
  have hm : StrictMono f := fun x y hxy ↦
    add_lt_add_left (mul_lt_mul_of_pos_left (show x.val < y.val from hxy) ha) b
  have hs : Function.Surjective f := by
    intro y
    have hc : (y.val - b) / a ∈ Ioo (-1 : ℝ) 1 := by
      rw [mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
      constructor <;> linarith [y.property.1, y.property.2]
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    change a * ((y.val - b) / a) + b = y.val
    field_simp
    ring
  exact (orderIsoIooNegOneOne ℝ).trans (hm.orderIsoOfSurjective _ hs)

theorem move_in_gap {l r x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    ∃ g : ℝ ≃o ℝ, g x = y ∧ ∀ z ∉ Ioo l r, g z = z := by
  let e := intervalIso (hx.1.trans hx.2)
  let k := e.symm.trans ((OrderIso.addRight (e.symm ⟨y, hy⟩ - e.symm ⟨x, hx⟩)).trans e)
  have hk : k ⟨x, hx⟩ = ⟨y, hy⟩ := by
    change e (e.symm ⟨x, hx⟩ + (e.symm ⟨y, hy⟩ - e.symm ⟨x, hx⟩)) = _
    rw [add_sub_cancel, e.apply_symm_apply]
  let f (z : ℝ) := if h : z ∈ Ioo l r then (k ⟨z, h⟩).val else z
  have hm : StrictMono f := by
    intro u v huv
    unfold f
    split_ifs with hu hv hv
    · exact k.strictMono (show (⟨u, hu⟩ : Ioo l r) < ⟨v, hv⟩ from huv)
    · have := (k ⟨u, hu⟩).property
      simp only [mem_Ioo] at *
      grind
    · have := (k ⟨v, hv⟩).property
      simp only [mem_Ioo] at *
      grind
    · exact huv
  have hs : Function.Surjective f := by
    intro z
    by_cases hz : z ∈ Ioo l r
    · obtain ⟨w, hw⟩ := k.surjective ⟨z, hz⟩
      exact ⟨w.val, by rw [show f w.val = (k w).val from dif_pos w.property, hw]⟩
    · exact ⟨z, dif_neg hz⟩
  refine ⟨hm.orderIsoOfSurjective f hs, ?_, ?_⟩
  · change f x = y
    exact (dif_pos hx).trans (congrArg Subtype.val hk)
  · intro z hz
    change f z = z
    exact dif_neg hz

/-- All secants in the two intervals have matching signs, including horizontal ones. -/
def ParallelSigns (u v : ℝ → ℝ) (l r : ℝ) :=
  ∀ a b c d : ℝ, l ≤ a → a < b → b ≤ r → l ≤ c → c < d → d ≤ r →
    Same (u b - u a) (v d - v c)

variable {u v : ℝ → ℝ} {l r x : ℝ}

private theorem crossing (hu : Continuous u) {a b : ℝ} (hab : a < b)
    (hs : u a < 0 ∧ 0 < u b ∨ u b < 0 ∧ 0 < u a) :
    ∃ y ∈ Ioo a b, u y = 0 := by
  rcases hs with h|h
  · exact intermediate_value_Ioo hab.le hu.continuousOn h
  · exact intermediate_value_Ioo' hab.le hu.continuousOn h

theorem ParallelSigns.match_root (hs : ParallelSigns u v l r)
    (hv : Continuous v) (hl : Same (u l) (v l)) (hr : Same (u r) (v r))
    (hx : x ∈ Ioo l r) (hu0 : u x = 0) (hv0 : v x ≠ 0) :
    ∃ y ∈ Ioo l r, v y = 0 ∧ ∀ z ∈ Ioo l r, u z = 0 → z = x := by
  obtain ⟨ha, hb⟩ := hx
  have h₁ := hs l x l x le_rfl ha hb.le le_rfl ha hb.le
  have h₂ := hs x r l x ha.le hb le_rfl le_rfl ha hb.le
  have ho : v l < 0 ∧ 0 < v r ∨ v r < 0 ∧ 0 < v l := by
    unfold Same at *
    grind
  obtain ⟨y, hy, hy0⟩ := crossing hv (ha.trans hb) ho
  refine ⟨y, hy, hy0, ?_⟩
  rintro z ⟨hz, hz'⟩ hz0
  rcases lt_trichotomy z x with h|h|h
  · have hh := hs z x l x hz.le h hb.le le_rfl ha hb.le
    unfold Same at *
    grind
  · exact h
  · have hh := hs x z l x ha.le h hz'.le le_rfl ha hb.le
    unfold Same at *
    grind

theorem ParallelSigns.same (hs : ParallelSigns u v l r)
    (hu : Continuous u) (hl : Same (u l) (v l)) (hr : Same (u r) (v r))
    (hx : x ∈ Ioo l r) (hz : ∀ y ∈ Ioo l r, u y = 0 → v y = 0) :
    Same (u x) (v x) := by
  obtain ⟨ha, hb⟩ := hx
  by_contra h
  have h₀ : u x ≠ 0 := by
    intro he
    have := hz x ⟨ha, hb⟩ he
    unfold Same at h
    grind
  have hn₁ : ¬(u l < 0 ∧ 0 < u x ∨ u x < 0 ∧ 0 < u l) := by
    intro hop
    obtain ⟨y, ⟨hy, hy'⟩, hy0⟩ := crossing hu ha hop
    have hev := hz y ⟨hy, hy'.trans hb⟩ hy0
    have hc := hs y x y x hy.le hy' hb.le hy.le hy' hb.le
    rw [hy0, hev, sub_zero, sub_zero] at hc
    exact h hc
  have hn₂ : ¬(u x < 0 ∧ 0 < u r ∨ u r < 0 ∧ 0 < u x) := by
    intro hop
    obtain ⟨y, ⟨hy, hy'⟩, hy0⟩ := crossing hu hb hop
    have hev := hz y ⟨ha.trans hy, hy'⟩ hy0
    have hc := hs x y x y ha.le hy hy'.le ha.le hy hy'.le
    rw [hy0, hev, zero_sub, zero_sub] at hc
    exact h (by simpa using hc.neg)
  have h₁ := hs l x l x le_rfl ha hb.le le_rfl ha hb.le
  have h₂ := hs x r l x ha.le hb le_rfl le_rfl ha hb.le
  have h₃ := hs l x x r le_rfl ha hb.le ha.le hb le_rfl
  unfold Same at *
  grind

end
end VibeMath.Algebraic

-- From VibeMath/Algebraic/Alignment.lean

/-!
# Lifting a sign diagram by one polynomial

The old family contains the derivative. Between successive cuts its sign is
constant. If the new polynomial agrees at the cuts, the two sign diagrams can
be aligned by matching at most one extra root inside each gap.
-/

namespace VibeMath.Algebraic
noncomputable section
open Polynomial Set

variable {R : Type*} [CommRing R] {G : Finset R[X]} {φ ψ : R →+* ℝ}
  {p : R[X]} {e : ℝ ≃o ℝ}

structure Aligned (G : Finset R[X]) (φ ψ : R →+* ℝ) (e : ℝ ≃o ℝ) : Prop where
  low : e (-1) = -1
  high : e 1 = 1
  signs : ∀ x ∈ window, Agree G (extend φ x) (extend ψ (e x))

lemma Aligned.mem (h : Aligned G φ ψ e) {x : ℝ} (hx : x ∈ window) : e x ∈ window :=
  ⟨h.low.symm.trans_le (e.monotone hx.1), (e.monotone hx.2).trans_eq h.high⟩

structure Ready (G : Finset R[X]) (φ ψ : R →+* ℝ) (e : ℝ ≃o ℝ) (p : R[X]) : Prop
    extends Aligned G φ ψ e where
  at_cut : ∀ x ∈ window, x ∈ cuts φ G → Same (extend φ x p) (extend ψ (e x) p)

def fiber (φ : R →+* ℝ) (p : R[X]) (x : ℝ) : ℝ := extend φ x p

theorem fiber_continuous (φ : R →+* ℝ) (p : R[X]) : Continuous (fiber φ p) := by
  simp only [show fiber φ p = fun x ↦ (p.map φ).eval x from funext fun x ↦ extend_eval φ x p]
  exact (p.map φ).continuous

private lemma secant (φ : R →+* ℝ) (p : R[X]) {x y : ℝ} (hxy : x < y) :
    ∃ t ∈ Ioo x y, Same (fiber φ p y - fiber φ p x) (extend φ t (derivative p)) := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope _ hxy (p.map φ).continuous.continuousOn
    (p.map φ).differentiable.differentiableOn
  rw [Polynomial.deriv, derivative_map] at he
  refine ⟨t, ht, ?_⟩
  rw [fiber, fiber, extend_eval, extend_eval, extend_eval, he]
  exact (Same.div_pos_right _ (sub_pos.mpr hxy)).symm

theorem Aligned.parallel (h : Aligned G φ ψ e) (hd : derivative p ∈ G)
    {l r : ℝ} (hl : -1 ≤ l) (hr : r ≤ 1) (hg : ∀ z ∈ Ioo l r, z ∉ cuts φ G) :
    ParallelSigns (fiber φ p) (fiber ψ p ∘ e) l r := by
  intro a b c d ha hab hb hc hcd hd'
  obtain ⟨x, hx, h₁⟩ := secant φ p hab
  obtain ⟨y, hy, h₂⟩ := secant ψ p (e.strictMono hcd)
  have hx' : x ∈ Ioo l r := Ioo_subset_Ioo ha hb hx
  have hy' : e.symm y ∈ Ioo l r :=
    Ioo_subset_Ioo hc hd' ⟨e.lt_symm_apply.mpr hy.1, e.symm_apply_lt.mpr hy.2⟩
  have hfree : ∀ z ∈ Ioo l r, z ∉ rootsOf φ G :=
    fun z hz hroot ↦ hg z hz (by simp [cuts, hroot])
  have hi := no_cut hfree hx' hy' _ hd
  have hj := h.signs _ ⟨hl.trans hy'.1.le, hy'.2.le.trans hr⟩ _ hd
  rw [e.apply_symm_apply] at hj
  exact h₁.trans (hi.trans (hj.trans h₂.symm))

private lemma around {x : ℝ} (hx : x ∈ window) (hn : x ∉ cuts φ G) :
    ∃ l ∈ cuts φ G, ∃ r ∈ cuts φ G, l ∈ window ∧ r ∈ window ∧ x ∈ Ioo l r ∧
      ∀ z ∈ Ioo l r, z ∉ cuts φ G := by
  obtain ⟨l, hl, r, hr, hL, hR, hx', he⟩ := gap (by simp [cuts]) (by simp [cuts]) hx hn
  exact ⟨l, hl, r, hr, ⟨hL, hx'.1.le.trans hx.2⟩, ⟨hx.1.trans hx'.2.le, hR⟩, hx', he⟩

private lemma Ready.reparametrize (h : Ready G φ ψ e p) {l r : ℝ} (hl : -1 ≤ l)
    (hr : r ≤ 1) (hg : ∀ z ∈ Ioo l r, z ∉ cuts φ G)
    (g : ℝ ≃o ℝ) (hf : ∀ z ∉ Ioo l r, g z = z) : Ready G φ ψ (g.trans e) p := by
  have gl : g l = l := hf _ (by simp)
  have gr : g r = r := hf _ (by simp)
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · exact (congrArg e (hf (-1) (fun hz ↦ hl.not_gt hz.1))).trans h.low
    · exact (congrArg e (hf 1 (fun hz ↦ hr.not_gt hz.2))).trans h.high
    · intro x hx
      change Agree G (extend φ x) (extend ψ (e (g x)))
      by_cases hi : x ∈ Ioo l r
      · have hx' : g x ∈ Ioo l r := ⟨gl.symm.trans_lt (g.strictMono hi.1),
          (g.strictMono hi.2).trans_eq gr⟩
        refine (no_cut ?_ hi hx').trans (h.signs _ ⟨hl.trans hx'.1.le, hx'.2.le.trans hr⟩)
        exact fun z hz hroot ↦ hg z hz (by simp [cuts, hroot])
      · rw [hf _ hi]
        exact h.signs x hx
  · intro x hx hc
    rw [OrderIso.trans_apply, hf _ (fun hz ↦ hg x hz hc)]
    exact h.at_cut x hx hc

/-- Match a finite set of roots by changes of parameter supported inside gaps. -/
private theorem match_many (h : Ready G φ ψ e p) (hd : derivative p ∈ G) (S : Finset ℝ) :
    ∃ f : ℝ ≃o ℝ, Ready G φ ψ f p ∧
      ∀ z ∈ S, z ∈ window → fiber φ p z = 0 → fiber ψ p (f z) = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨e, h, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨f, hf, hs⟩ := ih
    by_cases hdone : x ∈ window → fiber φ p x = 0 → fiber ψ p (f x) = 0
    · refine ⟨f, hf, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hdone
      · exact hs z hz
    push Not at hdone
    obtain ⟨hx, hu, hv⟩ := hdone
    have hn : x ∉ cuts φ G := fun hc ↦ hv ((hf.at_cut _ hx hc).zero.mp hu)
    obtain ⟨l, hl, r, hr, hL, hR, hi, hg⟩ := around hx hn
    have hp := hf.parallel hd hL.1 hR.2 hg
    obtain ⟨y, hy, he, huniq⟩ := hp.match_root ((fiber_continuous ψ p).comp f.continuous)
      (hf.at_cut _ hL hl) (hf.at_cut _ hR hr) hi hu hv
    obtain ⟨g, hgy, hfix⟩ := move_in_gap hi hy
    refine ⟨g.trans f, hf.reparametrize hL.1 hR.2 hg g hfix, ?_⟩
    intro z hz hzw hz0
    rw [OrderIso.trans_apply]
    by_cases e : z = x
    · rw [e, hgy]
      exact he
    · rw [hfix z (fun him ↦ e (huniq z him hz0))]
      exact hs z ((Finset.mem_insert.mp hz).resolve_left e) hzw hz0

theorem Ready.lift [DecidableEq R[X]] (h : Ready G φ ψ e p) (hd : derivative p ∈ G) :
    ∃ f : ℝ ≃o ℝ, Aligned (insert p G) φ ψ f := by
  obtain ⟨f, hf, hs⟩ := match_many h hd (p.map φ).roots.toFinset
  refine ⟨f, hf.low, hf.high, ?_⟩
  intro x hx q hq
  rcases Finset.mem_insert.mp hq with heq|hq
  · subst q
    by_cases hc : x ∈ cuts φ G
    · exact hf.at_cut x hx hc
    obtain ⟨l, hl, r, hr, hL, hR, hi, hg⟩ := around hx hc
    have hp := hf.parallel hd hL.1 hR.2 hg
    apply hp.same (fiber_continuous φ p) (hf.at_cut _ hL hl) (hf.at_cut _ hR hr) hi
    intro y hy hy0
    have hyw : y ∈ window := ⟨hL.1.trans hy.1.le, hy.2.le.trans hR.2⟩
    by_cases hn : p.map φ = 0
    · have hzero (z) : fiber φ p z = 0 := by simp [fiber, extend_eval, hn]
      have hz := (hf.at_cut l hL hl).zero.mp (hzero l)
      have he := hp l y l y le_rfl hy.1 hy.2.le le_rfl hy.1 hy.2.le
      have hh := he.zero.mp (by rw [hzero, hzero, sub_self])
      exact (sub_eq_zero.mp hh).trans hz
    · apply hs y _ hyw hy0
      rw [Multiset.mem_toFinset, mem_roots hn, IsRoot, ← extend_eval]
      exact hy0
  · exact hf.signs x hx q hq

end
end VibeMath.Algebraic

-- From VibeMath/Algebraic/Remainders.lean

/-!
# Recovering signs at a root by polynomial arithmetic

Pseudo-division works over the entire polynomial coefficient ring. We include
each possible positive-degree truncation, so a vanishing leading coefficient
after specialization causes no loss of information.
-/

namespace VibeMath.Algebraic
noncomputable section
open Polynomial

variable {R : Type*} [CommRing R] {φ ψ : R →+* ℝ} {x y : ℝ} {p q : R[X]}

def remainder (p q : R[X]) : R[X] :=
  if _h : 0 < q.natDegree ∧ q.natDegree ≤ p.natDegree then
    remainder (q.cancelLeads p) q
  else p
termination_by p.natDegree
decreasing_by
  exact natDegree_cancelLeads_lt_of_natDegree_le_natDegree _h.2 (_h.1.trans_le _h.2)

theorem remainder_lt (p q : R[X]) (h : 0 < q.natDegree) :
    (remainder p q).natDegree < q.natDegree := by
  rw [remainder]
  split
  · exact remainder_lt _ _ h
  · omega
termination_by p.natDegree
decreasing_by
  rename_i hr
  exact natDegree_cancelLeads_lt_of_natDegree_le_natDegree hr.2 (hr.1.trans_le hr.2)

private lemma step_value (hle : q.natDegree ≤ p.natDegree) (h : extend φ x q = 0) :
    extend φ x (q.cancelLeads p) = φ q.leadingCoeff * extend φ x p := by
  simp [cancelLeads, Nat.sub_eq_zero_of_le hle, h]

theorem remainder_sign (p : R[X]) (ha : extend φ x q = 0) (hb : extend ψ y q = 0)
    (hs : Same (φ q.leadingCoeff) (ψ q.leadingCoeff)) (hn : φ q.leadingCoeff ≠ 0)
    (he : Same (extend φ x (remainder p q)) (extend ψ y (remainder p q))) :
    Same (extend φ x p) (extend ψ y p) := by
  rw [remainder] at he
  split at he
  · rename_i h
    have hi := remainder_sign (q.cancelLeads p) ha hb hs hn he
    rw [step_value h.2 ha, step_value h.2 hb] at hi
    exact hs.cancel_left hn hi
  · exact he
termination_by p.natDegree
decreasing_by
  rename_i h
  exact natDegree_cancelLeads_lt_of_natDegree_le_natDegree h.2 (h.1.trans_le h.2)

variable [DecidableEq R]

def versions (q : R[X]) : Finset R[X] :=
  if _h : 0 < q.natDegree then insert q (versions q.eraseLead) else ∅
termination_by q.natDegree
decreasing_by exact (eraseLead_natDegree_le q).trans_lt (by omega)

lemma version_degree {r q : R[X]} (hr : r ∈ versions q) :
    0 < r.natDegree ∧ r.natDegree ≤ q.natDegree := by
  rw [versions] at hr
  split at hr
  · rename_i h
    rcases Finset.mem_insert.mp hr with hq|hr
    · exact hq.symm ▸ ⟨h, le_rfl⟩
    · obtain ⟨hp, hle⟩ := version_degree hr
      exact ⟨hp, hle.trans (q.eraseLead_natDegree_le.trans (Nat.sub_le _ _))⟩
  · simp at hr
termination_by q.natDegree
decreasing_by exact (eraseLead_natDegree_le q).trans_lt (by omega)

omit [DecidableEq R] in
private lemma erase_map (q : R[X]) (h : φ q.leadingCoeff = 0) :
    q.eraseLead.map φ = q.map φ := by
  rw [← self_sub_C_mul_X_pow]
  simp [h, -self_sub_C_mul_X_pow]

theorem usable_version (q : R[X]) (hn : q.map φ ≠ 0)
    (ha : extend φ x q = 0) (hb : extend ψ y q = 0)
    (hs : Agree ((versions q).image leadingCoeff) φ ψ) :
    ∃ r ∈ versions q, φ r.leadingCoeff ≠ 0 ∧ extend φ x r = 0 ∧ extend ψ y r = 0 := by
  have hd : 0 < q.natDegree := by
    by_contra! he
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he)
    rw [hc, extend_C] at ha
    apply hn
    rw [hc, map_C, ha, map_zero]
  rw [versions, dif_pos hd] at hs ⊢
  by_cases h : φ q.leadingCoeff = 0
  · have h' := (hs _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))).zero.mp h
    have hx : extend φ x q.eraseLead = 0 := by
      rw [extend_eval, erase_map q h, ← extend_eval, ha]
    have hy : extend ψ y q.eraseLead = 0 := by
      rw [extend_eval, erase_map q h', ← extend_eval, hb]
    obtain ⟨r, hr, hv⟩ := usable_version q.eraseLead (by rwa [erase_map q h]) hx hy
      (hs.mono (Finset.image_subset_image (Finset.subset_insert _ _)))
    exact ⟨r, Finset.mem_insert_of_mem hr, hv⟩
  · exact ⟨q, Finset.mem_insert_self _ _, h, ha, hb⟩
termination_by q.natDegree
decreasing_by exact (eraseLead_natDegree_le q).trans_lt (by omega)

def leadingTests (G : Finset R[X]) : Finset R :=
  G.biUnion fun q ↦ (versions q).image leadingCoeff

def reductions (p : R[X]) (G : Finset R[X]) : Finset R[X] :=
  G.biUnion fun q ↦ (versions q).image fun r ↦ remainder p r

theorem reductions_lt {G : Finset R[X]} {n : ℕ} (h : ∀ q ∈ G, q.natDegree ≤ n)
    {r : R[X]} (hr : r ∈ reductions p G) : r.natDegree < n := by
  obtain ⟨q, hq, hs⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hp, hle⟩ := version_degree hv
  exact (remainder_lt _ _ hp).trans_le (hle.trans (h q hq))

def baseTests (p : R[X]) (G : Finset R[X]) : Finset R :=
  insert (p.eval (-1)) (insert (p.eval 1) (leadingTests G))

theorem ready_of_reductions {G : Finset R[X]} {e : ℝ ≃o ℝ}
    (h : Aligned (G ∪ reductions p G) φ ψ e) (hb : Agree (baseTests p G) φ ψ) :
    Ready G φ ψ e p := by
  refine ⟨⟨h.low, h.high, fun z hz ↦ (h.signs z hz).left⟩, ?_⟩
  intro z hz hc
  simp only [cuts, Finset.mem_insert] at hc
  rcases hc with rfl|rfl|hr
  · rw [h.low]
    have he := hb _ (Finset.mem_insert_self _ _)
    rw [← eval_map_apply, ← eval_map_apply (f := ψ)] at he
    simpa [extend_eval] using he
  · rw [h.high]
    have he := hb _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [← eval_map_apply, ← eval_map_apply (f := ψ)] at he
    simpa [extend_eval] using he
  obtain ⟨q, hq, hn, hq0⟩ := mem_rootsOf.mp hr
  have ha : extend φ z q = 0 := (extend_eval _ _ _).trans hq0
  have ha' := ((h.signs z hz).left q hq).zero.mp ha
  have hl : Agree ((versions q).image leadingCoeff) φ ψ := by
    intro t ht
    exact hb _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨q, hq, ht⟩)))
  obtain ⟨r, hv, hne, h₁, h₂⟩ := usable_version q hn ha ha' hl
  refine remainder_sign p h₁ h₂ (hl _ (Finset.mem_image_of_mem _ hv)) hne ?_
  exact (h.signs z hz).right _ (Finset.mem_biUnion.mpr
    ⟨q, hq, Finset.mem_image.mpr ⟨r, hv, rfl⟩⟩)

end
end VibeMath.Algebraic

-- From VibeMath/Algebraic/Projection.lean

/-!
# Finite projection of sign tests in a closed interval

Remove one polynomial of highest degree, adding its derivative and lower-degree
pseudo-remainders. Degree and the number of remaining polynomials of that degree
decrease lexicographically. Matching the projected signs suffices to lift the
whole sign diagram, including equalities and specializations of lower degree.
-/

namespace VibeMath.Algebraic
noncomputable section
open Polynomial Set

variable {R : Type*} [CommRing R] [DecidableEq R]
  {φ ψ : R →+* ℝ} {G : Finset R[X]} {n k : ℕ} {p : R[X]}

namespace Projection

def top (n : ℕ) (G : Finset R[X]) := G.filter fun q ↦ q.natDegree = n

def rest (p : R[X]) (G : Finset R[X]) := insert (derivative p) (G.erase p)

def next (p : R[X]) (G : Finset R[X]) := rest p G ∪ reductions p (rest p G)

private lemma rest_le (hg : ∀ q ∈ G, q.natDegree ≤ n + 1)
    (hp : p ∈ top (n + 1) G) {q : R[X]} (hq : q ∈ rest p G) :
    q.natDegree ≤ n + 1 ∧ (q.natDegree = n + 1 → q ∈ G.erase p) := by
  rcases Finset.mem_insert.mp hq with eq|hq
  · subst q
    have hd := (Finset.mem_filter.mp hp).2
    have hlt := natDegree_derivative_lt (show p.natDegree ≠ 0 from by omega)
    exact ⟨by omega, by omega⟩
  · exact ⟨hg _ (Finset.mem_of_mem_erase hq), fun _ ↦ hq⟩

private lemma next_le (hg : ∀ q ∈ G, q.natDegree ≤ n + 1)
    (hp : p ∈ top (n + 1) G) (hk : (top (n + 1) G).card ≤ k + 1) :
    (∀ q ∈ next p G, q.natDegree ≤ n + 1) ∧ (top (n + 1) (next p G)).card ≤ k := by
  have hr : ∀ r ∈ reductions p (rest p G), r.natDegree < n + 1 :=
    fun _ hr ↦ reductions_lt (fun _ h ↦ (rest_le hg hp h).1) hr
  have hsub : top (n + 1) (next p G) ⊆ (top (n + 1) G).erase p := by
    intro q hq
    obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
    rcases Finset.mem_union.mp hq with h|h
    · obtain ⟨hne, hg'⟩ := Finset.mem_erase.mp ((rest_le hg hp h).2 hd)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hg', hd⟩⟩
    · exact False.elim ((hr q h).ne hd)
  refine ⟨?_, (Finset.card_le_card hsub).trans ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · exact (rest_le hg hp h).1
    · exact (hr q h).le
  · rw [Finset.card_erase_of_mem hp]
    omega

/-- Explicit fuel bounds for the inner pass and the outer degree recursion. -/
def projectAux (n k : ℕ) (G : Finset R[X]) : Finset R :=
  match n, k with
  | 0, _ => G.image (fun q ↦ q.coeff 0)
  | n + 1, 0 => projectAux n G.card G
  | n + 1, k + 1 =>
    if h : (top (n + 1) G).Nonempty then
      let p := h.choose
      baseTests p (rest p G) ∪ projectAux (n + 1) k (next p G)
    else projectAux n G.card G
termination_by (n, k)

omit [DecidableEq R] in
private theorem lower_bound (hg : ∀ q ∈ G, q.natDegree ≤ n + 1)
    (he : ¬ (top (n + 1) G).Nonempty) : ∀ q ∈ G, q.natDegree ≤ n := by
  intro q hq
  have hne : q.natDegree ≠ n + 1 := fun hd ↦ he ⟨q, Finset.mem_filter.mpr ⟨hq, hd⟩⟩
  exact Nat.le_of_lt_succ ((hg q hq).lt_of_ne hne)

private theorem projectAux_spec (n k : ℕ) (G : Finset R[X])
    (hg : ∀ q ∈ G, q.natDegree ≤ n) (hk : (top n G).card ≤ k)
    (ha : Agree (projectAux n k G) φ ψ) :
    ∃ e : ℝ ≃o ℝ, Aligned G φ ψ e := by
  induction n generalizing k G with
  | zero =>
    rw [projectAux] at ha
    refine ⟨OrderIso.refl ℝ, rfl, rfl, ?_⟩
    intro x _ p hp
    have he := ha _ (Finset.mem_image_of_mem (fun q : R[X] ↦ q.coeff 0) hp)
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hg p hp)), extend_C, extend_C]
    exact he
  | succ n ih =>
    induction k generalizing G with
    | zero =>
      have he : ¬(top (n + 1) G).Nonempty := fun h ↦ (Finset.card_pos.mpr h).not_ge hk
      rw [projectAux] at ha
      exact ih G.card G (lower_bound hg he) (Finset.card_filter_le _ _) ha
    | succ k inner =>
      rw [projectAux] at ha
      split at ha
      · rename_i h
        let p := h.choose
        have hp : p ∈ top (n + 1) G := h.choose_spec
        obtain ⟨hb, hc⟩ := next_le hg hp hk
        obtain ⟨e, he⟩ := inner (next p G) hb hc ha.right
        have ht : Ready (rest p G) φ ψ e p := ready_of_reductions he ha.left
        obtain ⟨f, hf⟩ := ht.lift (Finset.mem_insert_self _ _)
        refine ⟨f, hf.low, hf.high, fun x hx ↦ (hf.signs x hx).mono ?_⟩
        intro q hq
        by_cases heq : q = p
        · exact Finset.mem_insert.mpr (.inl heq)
        · exact Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hq⟩))
      · rename_i h
        exact ih G.card G (lower_bound hg h) (Finset.card_filter_le _ _) ha

end Projection

open Projection

/-- Tests on the coefficient ring only, eliminating one bounded variable. -/
def project (G : Finset R[X]) : Finset R :=
  projectAux (G.sup natDegree) G.card G

theorem project_spec (ha : Agree (project G) φ ψ) :
    ∃ e : ℝ ≃o ℝ, Aligned G φ ψ e :=
  projectAux_spec _ _ _ (fun _ h ↦ Finset.le_sup h) (Finset.card_filter_le _ _) ha

/-- Lift to one of finitely many real roots or interval midpoints. -/
theorem lift_sample (ha : Agree (project G) φ ψ) {x : ℝ} (hx : x ∈ window) :
    ∃ y ∈ samples ψ G, Agree G (extend φ x) (extend ψ y) := by
  obtain ⟨e, he⟩ := project_spec ha
  obtain ⟨y, hy, ha'⟩ := sample_agrees ψ G (he.mem hx)
  exact ⟨y, hy, (he.signs x hx).trans ha'⟩

end
end VibeMath.Algebraic

-- From VibeMath/Algebraic/Selection.lean

/-!
# Attained minima with two bounded parameters

The polynomial tower adjoins the value first, then the two rectangle
coordinates. An attained least feasible value must be a real root of a
nonzero projected polynomial. Lift twice using finite closed-interval samples.
-/

namespace VibeMath.Algebraic
noncomputable section
open Polynomial Set

variable {R : Type*} [CommRing R] {φ : R →+* ℝ}

theorem smaller_sample {G : Finset R[X]} {x : ℝ} (hx : x ∉ rootsOf φ G) :
    ∃ y < x, Agree G (extend φ x) (extend φ y) := by
  have ho : IsOpen (↑(rootsOf φ G) : Set ℝ)ᶜ := (rootsOf φ G).finite_toSet.isClosed.isOpen_compl
  obtain ⟨l, r, hi, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  obtain ⟨y, hl, hy⟩ := exists_between hi.1
  exact ⟨y, hy, no_cut (fun _ h ↦ hs h) hi ⟨hl, hy.trans hi.2⟩⟩

abbrev Tower (R : Type*) [CommRing R] := Polynomial (Polynomial (Polynomial R))

/-- A proposed bound and a pair of coordinates in the closed square. -/
structure Point where
  v : ℝ
  q : window
  u : window
deriving DecidableEq

def atPoint (φ : R →+* ℝ) (z : Point) : Tower R →+* ℝ :=
  extend (extend (extend φ z.v) z.q) z.u

def boundedSamples (φ : R →+* ℝ) (G : Finset R[X]) : Finset window :=
  (samples φ G).attach.image fun x ↦ ⟨x.val, sample_mem x.property⟩

theorem mem_boundedSamples {G : Finset R[X]} {x : ℝ} (hx : x ∈ samples φ G) :
    (⟨x, sample_mem hx⟩ : window) ∈ boundedSamples φ G :=
  Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩

variable [DecidableEq R]

def liftAt (φ : R →+* ℝ) (G : Finset (Tower R)) (v : ℝ) : Finset Point :=
  (boundedSamples (extend φ v) (project G)).biUnion fun q ↦
    (boundedSamples (extend (extend φ v) q) G).image fun u ↦ ⟨v, q, u⟩

/-- A finite list obtained solely from polynomial coefficients, arithmetic,
comparisons, and univariate real roots. -/
def candidates (φ : R →+* ℝ) (G : Finset (Tower R)) : Finset Point :=
  (rootsOf φ (project (project G))).biUnion (liftAt φ G)

theorem liftAt_spec {G : Finset (Tower R)} {z : Point} {v : ℝ}
    (ha : Agree (project (project G)) (extend φ z.v) (extend φ v)) :
    ∃ w ∈ liftAt φ G v, w.v = v ∧ Agree G (atPoint φ z) (atPoint φ w) := by
  obtain ⟨q, hq, he⟩ := lift_sample ha z.q.property
  obtain ⟨u, hu, hf⟩ := lift_sample he z.u.property
  refine ⟨⟨v, ⟨q, sample_mem hq⟩, ⟨u, sample_mem hu⟩⟩, ?_, rfl, hf⟩
  exact Finset.mem_biUnion.mpr ⟨_, mem_boundedSamples hq,
    Finset.mem_image.mpr ⟨_, mem_boundedSamples hu, rfl⟩⟩

/-- An attained minimum of a predicate decided by signs is represented exactly.
This includes minima that occur only at equalities. -/
theorem minimum_sample (φ : R →+* ℝ) (G : Finset (Tower R)) (P : Point → Prop)
    (ht : ∀ z w, Agree G (atPoint φ z) (atPoint φ w) → P z → P w)
    (z : Point) (hz : P z) (hm : ∀ w, P w → z.v ≤ w.v) :
    ∃ w ∈ candidates φ G, w.v = z.v ∧ P w := by
  have hr : z.v ∈ rootsOf φ (project (project G)) := by
    by_contra hn
    obtain ⟨v, hv, ha⟩ := smaller_sample hn
    obtain ⟨w, _, he, hw⟩ := liftAt_spec ha
    exact hv.not_ge ((hm w (ht z w hw hz)).trans_eq he)
  obtain ⟨w, hw, he, ha⟩ := liftAt_spec (φ := φ) (G := G) (z := z) (v := z.v)
    (fun _ _ ↦ .refl _)
  exact ⟨w, Finset.mem_biUnion.mpr ⟨_, hr, hw⟩, he, ht z w ha hz⟩

end
end VibeMath.Algebraic

-- From VibeMath/Algebraic/Formula.lean

/-!
# Translating rational formulas into polynomial sign tests

A branch records a numerator and a strictly positive denominator. The caller
specifies the tests needed on this pair. Branches for inverses handle zero
explicitly, and maxima compare cross products. All data are finite.
-/

namespace VibeMath.Algebraic
noncomputable section

variable {R Z : Type*} [CommRing R] {ρ : Z → R →+* ℝ} {f g : Z → ℝ}

structure FractionAt (φ : R →+* ℝ) (x : ℝ) (a b : R) : Prop where
  pos : 0 < φ b
  eq : x = φ a / φ b

structure Formula (ρ : Z → R →+* ℝ) (f : Z → ℝ) where
  visit : (R → R → Finset R) → Finset R
  spec : ∀ k x y, Agree (visit k) (ρ x) (ρ y) →
    ∃ a b, FractionAt (ρ x) (f x) a b ∧ FractionAt (ρ y) (f y) a b ∧
      Agree (k a b) (ρ x) (ρ y)

structure Decision (ρ : Z → R →+* ℝ) (P : Z → Prop) where
  tests : Finset R
  spec : ∀ x y, Agree tests (ρ x) (ρ y) → (P x ↔ P y)

namespace FractionAt
variable {φ : R →+* ℝ} {a b c d : R} {x y : ℝ}

theorem add (h : FractionAt φ x a b) (k : FractionAt φ y c d) :
    FractionAt φ (x + y) (a * d + c * b) (b * d) := by
  refine ⟨by rw [map_mul]; exact mul_pos h.pos k.pos, ?_⟩
  rw [h.eq, k.eq, map_add, map_mul, map_mul, map_mul]
  field_simp [h.pos.ne', k.pos.ne']

theorem mul (h : FractionAt φ x a b) (k : FractionAt φ y c d) :
    FractionAt φ (x * y) (a * c) (b * d) := by
  refine ⟨by rw [map_mul]; exact mul_pos h.pos k.pos, ?_⟩
  rw [h.eq, k.eq, map_mul, map_mul, div_mul_div_comm]

theorem inv (h : FractionAt φ x a b) (hn : φ a ≠ 0) :
    FractionAt φ x⁻¹ (b * a) (a * a) := by
  refine ⟨by rw [map_mul]; exact mul_self_pos.mpr hn, ?_⟩
  rw [h.eq, inv_div, map_mul, map_mul]
  field_simp

theorem inv_zero (h : FractionAt φ x a b) (hz : φ a = 0) :
    FractionAt φ x⁻¹ 0 1 := by
  exact ⟨by simp, by simp [h.eq, hz]⟩

theorem compare (h : FractionAt φ x a b) (k : FractionAt φ y c d) :
    y ≤ x ↔ 0 ≤ φ (a * d - c * b) := by
  rw [h.eq, k.eq, div_le_div_iff₀ k.pos h.pos, map_sub, map_mul, map_mul, sub_nonneg]

theorem signs (h : FractionAt φ x a b) : Same x (φ a) := by
  rw [h.eq]
  exact Same.div_pos_right _ h.pos

end FractionAt

namespace Formula

def congr (hf : Formula ρ f) (e : ∀ z, f z = g z) : Formula ρ g := (funext e) ▸ hf

def atom (ρ : Z → R →+* ℝ) (a : R) : Formula ρ (fun z ↦ ρ z a) where
  visit k := k a 1
  spec _ _ _ h := ⟨a, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, h⟩

def zero (ρ : Z → R →+* ℝ) : Formula ρ (fun _ ↦ 0) :=
  (atom ρ 0).congr fun _ ↦ map_zero _

def one (ρ : Z → R →+* ℝ) : Formula ρ (fun _ ↦ 1) :=
  (atom ρ 1).congr fun _ ↦ map_one _

def int (ρ : Z → R →+* ℝ) (a : ℤ) : Formula ρ (fun _ ↦ (a : ℝ)) :=
  (atom ρ (a : R)).congr fun _ ↦ map_intCast _ a

def two (ρ : Z → R →+* ℝ) : Formula ρ (fun _ ↦ 2) := (int ρ 2).congr fun _ ↦ by norm_num

def add (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ f z + g z) where
  visit k := hf.visit fun a b ↦ hg.visit fun c d ↦ k (a * d + c * b) (b * d)
  spec k x y h := by
    obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
    obtain ⟨c, d, hx', hy', hb⟩ := hg.spec _ x y ha
    exact ⟨_, _, hx.add hx', hy.add hy', hb⟩

def mul (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ f z * g z) where
  visit k := hf.visit fun a b ↦ hg.visit fun c d ↦ k (a * c) (b * d)
  spec k x y h := by
    obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
    obtain ⟨c, d, hx', hy', hb⟩ := hg.spec _ x y ha
    exact ⟨_, _, hx.mul hx', hy.mul hy', hb⟩

def neg (hf : Formula ρ f) : Formula ρ (fun z ↦ -f z) :=
  ((int ρ (-1)).mul hf).congr fun _ ↦ by simp

def sub (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ f z - g z) :=
  (hf.add hg.neg).congr fun _ ↦ (sub_eq_add_neg _ _).symm

def sq (hf : Formula ρ f) : Formula ρ (fun z ↦ f z ^ 2) :=
  (hf.mul hf).congr fun _ ↦ (pow_two _).symm

variable {ι : Type*} {F : ι → Z → ℝ}

def listSum (h : ∀ i, Formula ρ (F i)) (s : List ι) :
    Formula ρ (fun z ↦ (s.map fun i ↦ F i z).sum) := by
  induction s with
  | nil => exact (zero ρ).congr (by simp)
  | cons i _ ih => exact ((h i).add ih).congr (by simp)

def listProd (h : ∀ i, Formula ρ (F i)) (s : List ι) :
    Formula ρ (fun z ↦ (s.map fun i ↦ F i z).prod) := by
  induction s with
  | nil => exact (one ρ).congr (by simp)
  | cons i _ ih => exact ((h i).mul ih).congr (by simp)

def sum [Fintype ι] (h : ∀ i, Formula ρ (F i)) : Formula ρ (fun z ↦ ∑ i, F i z) :=
  (listSum h Finset.univ.toList).congr fun _ ↦ Finset.sum_map_toList _ _

def prod [Fintype ι] (h : ∀ i, Formula ρ (F i)) : Formula ρ (fun z ↦ ∏ i, F i z) :=
  (listProd h Finset.univ.toList).congr fun _ ↦ Finset.prod_map_toList _ _

variable [DecidableEq R]

def inv (hf : Formula ρ f) : Formula ρ (fun z ↦ (f z)⁻¹) where
  visit k := hf.visit fun a b ↦ insert a (k 0 1 ∪ k (b * a) (a * a))
  spec k x y h := by
    obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
    have hs := (ha a (Finset.mem_insert_self _ _)).zero
    have hb := ha.mono (Finset.subset_insert _ _)
    by_cases hz : ρ x a = 0
    · exact ⟨_, _, hx.inv_zero hz, hy.inv_zero (hs.mp hz), hb.left⟩
    · exact ⟨_, _, hx.inv hz, hy.inv (mt hs.mpr hz), hb.right⟩

def div (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ f z / g z) :=
  (hf.mul hg.inv).congr fun _ ↦ (div_eq_mul_inv _ _).symm

def max (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ Max.max (f z) (g z)) where
  visit k := hf.visit fun a b ↦ hg.visit fun c d ↦ insert (a * d - c * b) (k a b ∪ k c d)
  spec k x y h := by
    obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
    obtain ⟨c, d, hx', hy', hb⟩ := hg.spec _ x y ha
    have hs := (hb _ (Finset.mem_insert_self _ _)).nonneg
    have he := (hx.compare hx').trans (hs.trans (hy.compare hy').symm)
    have hc := hb.mono (Finset.subset_insert _ _)
    by_cases hz : g x ≤ f x
    · rw [max_eq_left hz, max_eq_left (he.mp hz)]
      exact ⟨a, b, hx, hy, hc.left⟩
    · rw [max_eq_right (le_of_not_ge hz), max_eq_right (le_of_not_ge (mt he.mpr hz))]
      exact ⟨c, d, hx', hy', hc.right⟩

def signTests (hf : Formula ρ f) := hf.visit fun a _ ↦ {a}

omit [DecidableEq R] in
theorem same (hf : Formula ρ f) (x y : Z) (h : Agree hf.signTests (ρ x) (ρ y)) :
    Same (f x) (f y) := by
  obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
  exact hx.signs.trans ((ha a (Finset.mem_singleton_self _)).trans hy.signs.symm)

def neZero (hf : Formula ρ f) : Decision ρ (fun z ↦ f z ≠ 0) :=
  ⟨hf.signTests, fun x y h ↦ (hf.same x y h).zero.not⟩

def nonneg (hf : Formula ρ f) : Decision ρ (fun z ↦ 0 ≤ f z) :=
  ⟨hf.signTests, fun x y h ↦ (hf.same x y h).nonneg⟩

def le (hf : Formula ρ f) (hg : Formula ρ g) : Decision ρ (fun z ↦ f z ≤ g z) :=
  ⟨(hg.sub hf).signTests, fun x y h ↦ sub_nonneg.symm.trans
    (((hg.sub hf).same x y h).nonneg.trans sub_nonneg)⟩

end Formula

namespace Decision
variable {P Q : Z → Prop}

def congr (hp : Decision ρ P) (h : ∀ z, P z ↔ Q z) : Decision ρ Q :=
  ⟨hp.tests, fun x y ha ↦ (h x).symm.trans ((hp.spec x y ha).trans (h y))⟩

variable [DecidableEq R] {ι : Type*} {F : ι → Z → Prop}

def and (hp : Decision ρ P) (hq : Decision ρ Q) : Decision ρ (fun z ↦ P z ∧ Q z) :=
  ⟨hp.tests ∪ hq.tests, fun x y h ↦ and_congr (hp.spec x y h.left) (hq.spec x y h.right)⟩

def imp (hp : Decision ρ P) (hq : Decision ρ Q) : Decision ρ (fun z ↦ P z → Q z) :=
  ⟨hp.tests ∪ hq.tests, fun x y h ↦ imp_congr (hp.spec x y h.left) (hq.spec x y h.right)⟩

def allIn (s : Finset ι) (h : ∀ i, Decision ρ (F i)) :
    Decision ρ (fun z ↦ ∀ i ∈ s, F i z) where
  tests := s.biUnion fun i ↦ (h i).tests
  spec x y ha := by
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ (h i).spec x y ?_
    exact ha.mono (fun _ ht ↦ Finset.mem_biUnion.mpr ⟨i, hi, ht⟩)

def all [Fintype ι] (h : ∀ i, Decision ρ (F i)) : Decision ρ (fun z ↦ ∀ i, F i z) :=
  (allIn Finset.univ h).congr fun _ ↦ by simp

end Decision
end
end VibeMath.Algebraic

-- From VibeMath/Isoperimetric/BrunnMinkowski.lean

/-
Adapted from Jonathan Ho, Isoperimetric, commit 29768f8beeaf17295cdf3853d37da35d7e2b0a5f.
Released under the Apache License 2.0. See VibeMath/Isoperimetric/LICENSE in VibeMath.
The source combines Basic, PrekopaLeindler and BrunnMinkowski with updates
to the measure and integral proofs for Mathlib v4.33.1 and explicit measurability arguments.
https://github.com/hojonathanho/isoperimetric
-/

namespace VibeMath.BrunnMinkowski

lemma biSup_add_biSup
    {ι κ : Sort*}
    {p : ι → Prop} {q : κ → Prop} (hp : ∃ i, p i) (hq : ∃ j, q j)
    {f : ι → ENNReal} {g : κ → ENNReal} :
    (⨆ i, ⨆ _ : p i, f i) + (⨆ j, ⨆ _ : q j, g j) =
    (⨆ i, ⨆ j, ⨆ _ : p i, ⨆ _ : q j, f i + g j) := by
  apply le_antisymm
  · calc
      (⨆ x, ⨆ _ : p x, f x) + (⨆ y, ⨆ _ : q y, g y)
          = ⨆ x, ⨆ _ : p x, (f x + (⨆ y, ⨆ _ : q y, g y)) := by apply ENNReal.biSup_add' hp
      _ ≤ (⨆ x, ⨆ y, ⨆ _ : p x, ⨆ _ : q y, f x + g y) := by
        apply iSup₂_le
        intro x hx
        calc
          f x + (⨆ y, ⨆ _ : q y, g y) = ⨆ y, ⨆ _ : q y, (f x + g y) := by
            apply ENNReal.add_biSup' hq
          _ ≤ ⨆ x, ⨆ _ : p x, (⨆ y, ⨆ _ : q y, (f x + g y)) := by
            apply le_iSup₂ x hx
          _ = ⨆ x, ⨆ y, ⨆ _ : p x, ⨆ _ : q y, (f x + g y) := by
            apply iSup_congr; intro; exact iSup_comm
  simp only [iSup_le_iff]
  intro i j hi hj
  calc
    f i + g j ≤ (⨆ i, ⨆ (_ : p i), f i) + g j := by gcongr; apply le_iSup₂ i hi
    _ ≤ (⨆ i, ⨆ (_ : p i), f i) + ⨆ j, ⨆ (_ : q j), g j := by gcongr; apply le_iSup₂ j hj

lemma iSup_nonzero_of_nonzero {f : ℝ → ENNReal} (hf_nonzero : f ≠ 0) : iSup f ≠ 0 := by
  intro h
  apply hf_nonzero
  ext x
  simpa using le_iSup f x |>.trans_eq h

lemma iSup_min_nat (a : ENNReal) : ⨆ (n : ℕ), min a n = a := by
  apply iSup_eq_of_forall_le_of_forall_lt_exists_gt (by simp)
  intro w hw
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hw.trans_le le_top).ne
  exact ⟨n, by simp_all⟩

lemma iSup_min_nat_ne_top {ι : Sort*} (n : ℕ) (f : ι → ENNReal) :
    iSup (fun x ↦ min (f x) n) ≠ ⊤ := by
  apply ne_of_lt
  rw [iSup_lt_iff]
  use n
  exact ⟨ENNReal.natCast_lt_top n, fun x ↦ min_le_right (f x) ↑n⟩

lemma iSup_rpow_of_pos {ι : Sort*} {r : ℝ} (hr : r > 0) (f : ι → ENNReal) :
    (⨆ (i : ι), f i) ^ r = ⨆ (i : ι), f i ^ r :=
  (ENNReal.orderIsoRpow r hr).map_iSup f

open MeasureTheory Set
open scoped Pointwise

lemma brunn_minkowski_1d_compact
    {A B C : Set ℝ}
    (h : A + B ⊆ C)
    (hA_nonempty : A.Nonempty) (hA_compact : IsCompact A)
    (hB_nonempty : B.Nonempty) (hB_compact : IsCompact B)
    : volume A + volume B ≤ volume C := by
  -- Translate A, B to A', B' so that their intersection is {0}
  let A' := A + {-sSup A}
  let B' := B + {-sInf B}
  have h_inter_zero : A' ∩ B' = {0} := by
    ext x
    simp only [add_singleton, image_add_right, neg_neg, mem_inter_iff, mem_preimage,
      mem_singleton_iff, A', B']
    constructor
    · intro ⟨ha, hb⟩
      exact le_antisymm
        (nonpos_of_add_le_left (le_csSup hA_compact.bddAbove ha))
        (nonneg_of_le_add_left (csInf_le hB_compact.bddBelow hb))
    · intro hx
      simp only [hx, zero_add]
      exact ⟨hA_compact.sSup_mem hA_nonempty, hB_compact.sInf_mem hB_nonempty⟩
  calc
    volume C ≥ volume (A + B) := measure_mono h
    -- Replacing A+B with A'+B' preserves volume
    _ = volume (A + B + {-sSup A} + {-sInf B}) := by simp
    _ = volume (A' + B') := by
      congr 1; nth_rw 2 [add_assoc]; nth_rw 3 [add_comm]; rw [← add_assoc]; rw [add_assoc]
    -- The volume of A'+B' is at least that of A'∪B', since both A' and B' contain 0.
    _ ≥ volume (A' ∪ B') := by
      apply measure_mono
      rw [union_subset_iff]
      have h_zero_in_inter : 0 ∈ A' ∩ B' := by simp [h_inter_zero]
      exact ⟨subset_add_left A' h_zero_in_inter.2, subset_add_right B' h_zero_in_inter.1⟩
    -- Finish the proof using the fact that A' and B' have intersection {0}
    -- and using translation invariance of volume.
    _ = volume (A' ∪ B') + volume (A' ∩ B') := by simp [h_inter_zero]
    _ = volume A' + volume B' := by
      rw [measure_union_add_inter]
      exact (hB_compact.add isCompact_singleton).measurableSet
    _ = volume A + volume B := by simp [A', B']

lemma brunn_minkowski_1d_infinite
    {A B C : Set ℝ} (ha : volume A = ⊤) (hb : B.Nonempty) (hc : A + B ⊆ C) :
    volume A + volume B ≤ volume C := calc
  volume A + volume B = volume (A + {hb.some}) := by simp [ha]  -- since both sides = ⊤
  _ ≤ volume (A + B) := measure_mono (add_subset_add_left (singleton_subset_iff.mpr hb.some_mem))
  _ ≤ volume C := measure_mono hc

lemma brunn_minkowski_1d
    {A B C : Set ℝ}
    (h : A + B ⊆ C)
    (hA_nonempty : A.Nonempty) (hA_measurable : MeasurableSet A)
    (hB_nonempty : B.Nonempty) (hB_measurable : MeasurableSet B)
    : volume A + volume B ≤ volume C := by
  -- Deal with the cases when A or B have infinite volume.
  by_cases hvolAfinite : volume A = ⊤
  · exact brunn_minkowski_1d_infinite hvolAfinite hB_nonempty h
  by_cases hvolBfinite : volume B = ⊤
  · rw [add_comm] at ⊢ h
    exact brunn_minkowski_1d_infinite hvolBfinite hA_nonempty h
  -- Use inner regularity of Lebesgue measure to reduce to the case of compact A, B
  rw [hA_measurable.measure_eq_iSup_isCompact_of_ne_top hvolAfinite,
    hB_measurable.measure_eq_iSup_isCompact_of_ne_top hvolBfinite]
  -- Want to prove:
  --   (⨆ K, ⨆ (_ : K ⊆ A), ⨆ (_ : IsCompact K), volume K)
  --   + (⨆ K, ⨆ (_ : K ⊆ B), ⨆ (_ : IsCompact K), volume K)
  --   ≤ volume C
  -- We'll proceed by rewriting the LHS.
  have combine_sup_conditions {A : Set ℝ} :
      (⨆ K, ⨆ (_ : K ⊆ A), ⨆ (_ : IsCompact K), volume K) =
      (⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K), volume K) := by
    simp only [iSup_and]
  simp only [combine_sup_conditions]
  -- First, add in a nonempty condition:
  -- e.g. sup_{K ⊆ A} vol(K) = sup_{K ⊆ A, K nonempty} vol(K).
  have sup_vol_eq_sup_nonempty_vol {A : Set ℝ} :
      ⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K), volume K =
      ⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K ∧ K.Nonempty), volume K := by
    apply le_antisymm
    · apply iSup_le; intro K
      apply iSup_le; intro hK
      by_cases h : K.Nonempty
      · apply le_iSup₂_of_le K (by simp [hK, h])
        exact le_refl (volume K)
      rw [not_nonempty_iff_eq_empty] at h
      simp [h]
    apply iSup_le; intro K
    apply iSup_le; intro hK
    apply le_iSup₂_of_le K
    · exact le_refl (volume K)
    simp [hK]
  simp only [sup_vol_eq_sup_nonempty_vol]
  -- Next, write the sum of sups as a sup of sums.
  -- sup_{K ⊆ A, K nonempty} vol(K) + sup_{L ⊆ B, L nonempty} vol(L)
  -- == sup_{K, L ⊆ A, K and L nonempty} vol(K) + vol(L).
  have combine_sups :
      (⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K ∧ K.Nonempty), volume K)
      + (⨆ L, ⨆ (_ : L ⊆ B ∧ IsCompact L ∧ L.Nonempty), volume L)
      = ⨆ K, ⨆ L,
        ⨆ (_ : K ⊆ A ∧ IsCompact K ∧ K.Nonempty),
        ⨆ (_ : L ⊆ B ∧ IsCompact L ∧ L.Nonempty),
        volume K + volume L :=
    biSup_add_biSup
      (by use {hA_nonempty.some}; simp [hA_nonempty.some_mem])
      (by use {hB_nonempty.some}; simp [hB_nonempty.some_mem])
  rw [combine_sups]
  -- Finish using brunn_minkowski_1d_compact.
  apply iSup_le; intro K; apply iSup_le; intro L
  apply iSup_le; intro ⟨hKsubA, hKcompact, hKnonempty⟩
  apply iSup_le; intro ⟨hLsubA, hLcompact, hLnonempty⟩
  have hKplusLsubC : K + L ⊆ C := calc
    K + L ⊆ A + L := add_subset_add_right hKsubA
    _ ⊆ A + B := add_subset_add_left hLsubA
    _ ⊆ C := h
  exact brunn_minkowski_1d_compact hKplusLsubC hKnonempty hKcompact hLnonempty hLcompact

-- Utilities
lemma vol_superlevelset_measurable (f : ℝ → ENNReal)
    : Measurable (fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}) := by
  apply Antitone.measurable
  intro a b hab
  apply measure_mono
  simp only [ofPred_subset_ofPred]
  intro z hz
  calc
    ENNReal.ofReal a ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hab
    _ ≤ f z := hz

-- This is the layer cake formula.
-- The version of this theorem in mathlib (MeasureTheory.lintegral_eq_lintegral_meas_lt)
-- is for a ℝ-valued function instead of ENNReal-valued function.
lemma layercake {f : ℝ → ENNReal} (hf_measurable : Measurable f) :
    ∫⁻ (x : ℝ), f x = ∫⁻ (t : ℝ) in Ioi 0, volume {x : ℝ | ENNReal.ofReal t ≤ f x} := by
  let ind (x t : ℝ) : ENNReal := if ENNReal.ofReal t ≤ f x then 1 else 0
  calc
    ∫⁻ (x : ℝ), f x = ∫⁻ (x : ℝ), ∫⁻ (t : ℝ) in Ioi 0, ind x t := by
      congr; ext x; symm
      calc
        ∫⁻ (t : ℝ) in Ioi 0, ind x t
            = ∫⁻ (t : ℝ) in Ioi 0, {t : ℝ | ENNReal.ofReal t ≤ f x}.indicator 1 t := by
          simp [ind, indicator]
        _ = ∫⁻ (t : ℝ) in {t : ℝ | ENNReal.ofReal t ≤ f x} ∩ (Ioi 0), 1 := by
          apply setLIntegral_indicator
          exact measurableSet_le ENNReal.measurable_ofReal measurable_const
        _ = volume {t : ℝ | ENNReal.ofReal t ≤ f x ∧ 0 < t} := by apply setLIntegral_one
        _ = f x := by
          by_cases hinf : f x = ⊤
          · simp only [hinf, le_top, true_and]; exact Real.volume_Ioi
          calc
            volume {t | ENNReal.ofReal t ≤ f x ∧ 0 < t}
                = volume {t | t ≤ (f x).toReal ∧ 0 < t} := by
              congr; ext t; simp only [and_congr_left_iff]; intro
              exact ENNReal.ofReal_le_iff_le_toReal hinf
            _ = volume (Ioc 0 (f x).toReal) := by congr; aesop
            _ = ENNReal.ofReal (f x).toReal := by simp
            _ = f x := ENNReal.ofReal_toReal_eq_iff.mpr hinf
    _ = ∫⁻ (t : ℝ) in Ioi 0, ∫⁻ (x : ℝ), ind x t := by
      apply lintegral_lintegral_swap
      exact Measurable.aemeasurable <|
        Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
    _ = ∫⁻ (t : ℝ) in Ioi 0, volume {x : ℝ | ENNReal.ofReal t ≤ f x} := by
      congr; ext t
      calc
        ∫⁻ (x : ℝ), ind x t = ∫⁻ (x : ℝ), {x : ℝ | ENNReal.ofReal t ≤ f x}.indicator 1 x := by
          simp [ind, indicator]
        _ = ∫⁻ (x : ℝ) in {x : ℝ | ENNReal.ofReal t ≤ f x}, 1 := by
          apply lintegral_indicator
          exact measurableSet_le measurable_const hf_measurable
        _ = volume {x | ENNReal.ofReal t ≤ f x} := by apply setLIntegral_one

lemma lintegral_eq_vol_superlevelset_lintegral_01
    {f : ℝ → ENNReal} (hf_bound : f ≤ 1) (hf_measurable : Measurable f)
    : ∫⁻ x, f x = ∫⁻ t in Ioo 0 1, (fun t ↦ volume {x | ENNReal.ofReal t ≤ f x}) t := by
  let vf := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}
  calc
    ∫⁻ x, f x = ∫⁻ t in Ioi 0, vf t := layercake hf_measurable
    _ = ∫⁻ t in (Ioo 0 1 ∪ Ici 1), vf t := by simp
    _ = (∫⁻ t in Ioo 0 1, vf t) + (∫⁻ t in Ici 1, vf t) :=
      lintegral_union measurableSet_Ici (by simp [disjoint_left])
    _ = ∫⁻ t in Ioo 0 1, vf t := by
      suffices ∫⁻ t in Ici 1, vf t = 0 by simp [this]
      rw [setLIntegral_eq_zero_iff measurableSet_Ici (vol_superlevelset_measurable f)]
      suffices ∀ x : ℝ, x ∈ Ioi 1 → volume {x_1 | ENNReal.ofReal x ≤ f x_1} = 0 by
        apply ae_of_mem_of_ae_of_mem_inter_Ioo; intros; filter_upwards; intro c _
        simp_all only [mem_Ioi, mem_Ici, mem_inter_iff, mem_Ioo]
        exact this c (by linarith)
      intro a ha
      suffices {x | ENNReal.ofReal a ≤ f x} = ∅ by rw [this]; exact measure_empty
      apply eq_empty_of_forall_notMem
      intro x hx
      have : 1 < f x := calc
        1 < ENNReal.ofReal a := ENNReal.one_lt_ofReal.mpr ha
        _ ≤ f x := hx
      exact absurd this (not_lt.mpr (hf_bound x))

-- A form of the weighted AM-GM inequality
lemma weighted_amgm {θ a b : ℝ} (hθ : 0 < θ ∧ θ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    : ((1-θ)^(1-θ) * θ^θ)⁻¹ * a^(1-θ) * b^θ ≤ a + b := calc
  ((1-θ)^(1-θ) * θ^θ)⁻¹ * a^(1-θ) * b^θ = ((1-θ)^(1-θ))⁻¹ * a^(1-θ) * (θ^θ)⁻¹ * b^θ := by grind
  _ = ((1-θ)⁻¹)^(1-θ) * a^(1-θ) * (θ⁻¹)^θ * b^θ := by
    rw [Real.inv_rpow (by linarith), Real.inv_rpow (by linarith)]
  _ = ((1-θ)⁻¹*a)^(1-θ) * (θ⁻¹*b)^θ := by
    rw [Real.mul_rpow (by simp only [inv_nonneg, sub_nonneg]; linarith) ha,
      Real.mul_rpow (by simp only [inv_nonneg]; linarith) hb]
    ring
  _ ≤ (1-θ)*((1-θ)⁻¹*a) + θ*(θ⁻¹*b) :=
    Real.geom_mean_le_arith_mean2_weighted
      (by linarith) (by linarith) (by simp [hθ.2, ha]) (by simp [hθ.1, hb]) (by ring)
  _ = a + b := by grind

-- Prekopa-Leindler in 1 dimension assuming sup norm 1.
lemma prekopa_leindler_1d_normalized
    {θ : ℝ} {f g h : ℝ → ENNReal}
    (hθ : 0 < θ ∧ θ < 1)
    (hf_measurable : Measurable f) (hf_sup1 : iSup f = 1)
    (hg_measurable : Measurable g) (hg_sup1 : iSup g = 1)
    (hh_measurable : Measurable h)
    (hfgh : ∀ x y, (f x) ^ (1 - θ) * (g y) ^ θ ≤ h (x + y))
    : ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ (∫⁻ x, h x) := by
  -- {f>t} + {g>t} ⊆ {h>t}
  have h_superlevelset_incl : ∀ t : ℝ, 0 < t →
      {x | ENNReal.ofReal t ≤ f x} + {x | ENNReal.ofReal t ≤ g x}
      ⊆ {x | ENNReal.ofReal t ≤ h x} := by
    intro t ht
    rw [add_subset_iff]
    intro x hx y hy
    simp only [mem_ofPred_eq] at hx hy ⊢
    calc
      ENNReal.ofReal t = (ENNReal.ofReal t) ^ (1 - θ) * (ENNReal.ofReal t) ^ θ := by
        rw [← ENNReal.rpow_add (1-θ) θ (ne_of_gt (ENNReal.ofReal_pos.mpr ht)) ENNReal.ofReal_ne_top]
        simp
      _ ≤ f x ^ (1 - θ) * g y ^ θ := by
        gcongr
        · linarith
        linarith
      _ ≤ h (x + y) := hfgh x y
  -- vol({f>t}) + vol({g>t}) ≤ vol({h>t})
  let vf : ℝ → ENNReal := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}
  let vg : ℝ → ENNReal := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ g x}
  let vh : ℝ → ENNReal := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ h x}
  have h_vol_ineq : ∀ t : ℝ, 0 < t ∧ t < 1 → vf t + vg t ≤ vh t := by
    intro t ht
    have superlevelset_nonempty {f : ℝ → ENNReal} (hf_sup1 : iSup f = 1)
        : {x | ENNReal.ofReal t ≤ f x}.Nonempty := by
      apply nonempty_def.mpr
      suffices ∃ x, x ∈ {x | ENNReal.ofReal t < f x} by
        simp only [mem_ofPred_eq] at this ⊢
        rcases this with ⟨x, hx⟩
        use x
        exact le_of_lt hx
      simp only [mem_ofPred_eq]
      apply exists_lt_of_lt_ciSup
      simp only [hf_sup1, ENNReal.ofReal_lt_one, ht.2]
    exact brunn_minkowski_1d
      (h_superlevelset_incl t ht.1)
      (superlevelset_nonempty hf_sup1) (measurableSet_le measurable_const hf_measurable)
      (superlevelset_nonempty hg_sup1) (measurableSet_le measurable_const hg_measurable)
  -- integrate the volume inequality
  -- ∫_0^1 vol({f>t}) + vol({g>t}) dt ≤ ∫_0^1 vol({h>t}) dt ≤ ∫_0^∞ vol({h>t}) dt
  have h_vol_ineq_integral :
      (∫⁻ t in Ioo 0 1, vf t) + (∫⁻ t in Ioo 0 1, vg t) ≤ ∫⁻ t in Ioi 0, vh t := calc
    (∫⁻ t in Ioo 0 1, vf t) + (∫⁻ t in Ioo 0 1, vg t)
        = ∫⁻ t in Ioo 0 1, (vf t + vg t) := by
      rw [lintegral_add_left (vol_superlevelset_measurable f)]
    _ ≤ ∫⁻ t in Ioo 0 1, vh t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact h_vol_ineq t ht
    _ ≤ ∫⁻ t in Ioi 0, vh t := by apply lintegral_mono_set; grind
  -- Layer-cake formulas
  -- ∫ h = ∫_0^∞ vol({h>t}) dt, ∫ f = ∫_0^1 vol({f>t}) dt, ∫ g = ∫_0^1 vol({g>t}) dt
  let fint : ENNReal := ∫⁻ x, f x
  let gint : ENNReal := ∫⁻ x, g x
  let hint : ENNReal := ∫⁻ x, h x
  have hfint : fint = ∫⁻ t in Ioo 0 1, vf t :=
    have hf_bound : f ≤ 1 := by
      intro x; simp only [Pi.one_apply]; rw [← hf_sup1]; exact le_iSup_iff.mpr fun _ a ↦ a x
    lintegral_eq_vol_superlevelset_lintegral_01 hf_bound hf_measurable
  have hgint : gint = ∫⁻ t in Ioo 0 1, vg t :=
    have hg_bound : g ≤ 1 := by
      intro x; simp only [Pi.one_apply]; rw [← hg_sup1]; exact le_iSup_iff.mpr fun _ a ↦ a x
    lintegral_eq_vol_superlevelset_lintegral_01 hg_bound hg_measurable
  have hhint : hint = ∫⁻ t in Ioi 0, vh t := layercake hh_measurable
  -- implies ∫ f + ∫ g ≤ ∫ h
  have h_ineq_integral : fint + gint ≤ hint := by
    rw [← hhint, ← hfint, ← hgint] at h_vol_ineq_integral
    exact h_vol_ineq_integral
  -- quickly prove the result in the case of fint = ⊤ or gint = ⊤
  by_cases h_fint_eq_top : fint = ⊤
  · simp only [h_fint_eq_top, top_add, top_le_iff] at h_ineq_integral
    unfold fint at h_fint_eq_top; unfold hint at h_ineq_integral
    simp [h_fint_eq_top, h_ineq_integral]
  by_cases h_gint_eq_top : gint = ⊤
  · simp only [h_gint_eq_top, add_top, top_le_iff] at h_ineq_integral
    unfold gint at h_gint_eq_top; unfold hint at h_ineq_integral
    simp [h_gint_eq_top, h_ineq_integral]
  -- now fint and gint are both finite
  have weighted_amgm_factor_nonneg : 0 ≤ ((1-θ)^(1-θ) * θ^θ)⁻¹ := by
    rw [inv_nonneg]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) (1 - θ)) (Real.rpow_nonneg (by linarith) θ)
  calc
    ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * fint^(1-θ) * gint^θ =
        ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * ENNReal.ofReal ((fint^(1-θ)).toReal) * gint^θ := by
      congr; rw [ENNReal.ofReal_toReal]
      exact ENNReal.rpow_ne_top_of_nonneg (by linarith) h_fint_eq_top
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * ENNReal.ofReal (fint.toReal^(1-θ)) * gint^θ := by
      rw [← ENNReal.toReal_rpow]
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ)) * gint^θ := by
      rw [← ENNReal.ofReal_mul]; exact weighted_amgm_factor_nonneg
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ))
        * ENNReal.ofReal ((gint^θ).toReal) := by
      congr; rw [ENNReal.ofReal_toReal]
      exact ENNReal.rpow_ne_top_of_nonneg (by linarith) h_gint_eq_top
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ))
        * ENNReal.ofReal (gint.toReal^θ) := by
      rw [← ENNReal.toReal_rpow]
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ) * gint.toReal^θ) := by
      rw [← ENNReal.ofReal_mul]
      exact mul_nonneg weighted_amgm_factor_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg (1-θ))
    _ ≤ ENNReal.ofReal (fint.toReal + gint.toReal) :=
      ENNReal.ofReal_le_ofReal (weighted_amgm hθ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = ENNReal.ofReal (fint.toReal) + ENNReal.ofReal (gint.toReal) :=
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = fint + gint := by simp [h_fint_eq_top, h_gint_eq_top]
    _ ≤ hint := by exact h_ineq_integral

-- Prekopa-Leindler in 1 dimension assuming boundedness.
-- This removes the sup norm 1 assumption of prekopa_leindler_1d_normalized by scaling.
lemma prekopa_leindler_1d_bounded {θ : ℝ} {f g h : ℝ → ENNReal}
    (hθ : 0 < θ ∧ θ < 1)
    (hf_measurable : Measurable f) (hf_bounded : iSup f ≠ ⊤)
    (hg_measurable : Measurable g) (hg_bounded : iSup g ≠ ⊤)
    (hh_measurable : Measurable h)
    (hfgh : ∀ x y, (f x) ^ (1 - θ) * (g y) ^ θ ≤ h (x + y))
    : ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  -- If f = 0 or g = 0, the conclusion follows easily.
  by_cases hf_zero : f = 0
  · aesop
  by_cases hg_zero : g = 0
  · aesop
  -- From here on, we have f ≠ 0 and g ≠ 0.
  let f' := fun x ↦ (f x) * (iSup f)⁻¹
  let g' := fun x ↦ (g x) * (iSup g)⁻¹
  let h' := fun x ↦ (h x) * ((iSup f)⁻¹)^(1-θ) * ((iSup g)⁻¹)^θ
  let fint := ∫⁻ x, f x
  let gint := ∫⁻ x, g x
  let hint := ∫⁻ x, h x
  let f'int := ∫⁻ x, f' x
  let g'int := ∫⁻ x, g' x
  let h'int := ∫⁻ x, h' x
  let factor : ENNReal := ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹
  have iSupf_ne_zero : iSup f ≠ 0 := iSup_nonzero_of_nonzero hf_zero
  have iSupg_ne_zero : iSup g ≠ 0 := iSup_nonzero_of_nonzero hg_zero
  have iSupf_pos : 0 < iSup f := pos_of_ne_zero iSupf_ne_zero
  have iSupg_pos : 0 < iSup g := pos_of_ne_zero iSupg_ne_zero
  have iSupf_pow_ne_zero : (iSup f)^(1-θ) ≠ 0 :=
    (ne_of_lt (ENNReal.rpow_pos_of_nonneg iSupf_pos (by linarith))).symm
  have iSupg_pow_ne_zero : (iSup g)^θ ≠ 0 :=
    (ne_of_lt (ENNReal.rpow_pos_of_nonneg iSupg_pos (by linarith))).symm
  have iSupf_pow_ne_top : (iSup f)^(1-θ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg' iSupf_pos hf_bounded
  have iSupg_pow_ne_top : (iSup g)^θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg' iSupg_pos hg_bounded
  -- This is the result for the normalized functions f', g', h'.
  have normalized_result : factor * f'int^(1-θ) * g'int^θ ≤ h'int :=
    have f'_isup1 : iSup f' = 1 := by
      rw [← ENNReal.iSup_mul, ENNReal.mul_inv_cancel iSupf_ne_zero hf_bounded]
    have g'_isup1 : iSup g' = 1 := by
      rw [← ENNReal.iSup_mul, ENNReal.mul_inv_cancel iSupg_ne_zero hg_bounded]
    have hf'g'h' : ∀ x y, (f' x)^(1-θ) * (g' y)^θ ≤ h' (x + y) := by
      unfold f' g' h'
      intro x y
      calc
        (f x * (iSup f)⁻¹) ^ (1 - θ) * (g y * (iSup g)⁻¹) ^ θ
            = (f x)^(1 - θ) * ((iSup f)⁻¹) ^ (1 - θ) * (g y) ^ θ * ((iSup g)⁻¹)^θ := by
          rw [ENNReal.mul_rpow_of_nonneg, ENNReal.mul_rpow_of_nonneg]
          · ring
          · linarith
          linarith
        _ = (f x)^(1 - θ) * (g y) ^ θ * ((iSup f)⁻¹) ^ (1 - θ) * ((iSup g)⁻¹)^θ := by ring
        _ ≤ h' (x + y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hfgh x y) (by apply zero_le)) (by apply zero_le)
    prekopa_leindler_1d_normalized
      hθ
      (by fun_prop) f'_isup1
      (by fun_prop) g'_isup1
      (by fun_prop)
      hf'g'h'
  -- Manipulate the constant factors in normalized_result to obtain the final result for f, g, h.
  have f'int_to_fint : f'int = fint * (iSup f)⁻¹ := lintegral_mul_const (iSup f)⁻¹ hf_measurable
  have g'int_to_gint : g'int = gint * (iSup g)⁻¹ := lintegral_mul_const (iSup g)⁻¹ hg_measurable
  have h'int_to_hint : h'int = hint * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ := calc
    h'int = ∫⁻ x, ((h x) * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ) := by rfl
    _ = ∫⁻ x, ((h x) * ((iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ)) := by congr; ext x; ring
    _ = hint * ((iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ) := by rw [lintegral_mul_const]; exact hh_measurable
    _ = hint * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ := by ring
  change factor * fint^(1-θ) * gint^θ ≤ hint
  calc
    factor * fint^(1-θ) * gint^θ = factor * (f'int * iSup f)^(1-θ) * (g'int * iSup g)^θ := by
      rw [f'int_to_fint, g'int_to_gint]
      congr
      · exact (ENNReal.inv_mul_cancel_right iSupf_ne_zero hf_bounded).symm
      exact (ENNReal.inv_mul_cancel_right iSupg_ne_zero hg_bounded).symm
    _ = (factor * f'int^(1-θ) * g'int^θ) * ((iSup f)^(1-θ) * (iSup g)^θ) := by
      rw [ENNReal.mul_rpow_of_nonneg, ENNReal.mul_rpow_of_nonneg]
      · ring
      · linarith
      linarith
    _ ≤ h'int * ((iSup f)^(1-θ) * (iSup g)^θ) := by
      rw [ENNReal.mul_le_mul_iff_left]
      · exact normalized_result
      · rw [← pos_iff_ne_zero]; exact ENNReal.mul_pos iSupf_pow_ne_zero iSupg_pow_ne_zero
      · exact ENNReal.mul_ne_top iSupf_pow_ne_top iSupg_pow_ne_top
    _ = (hint * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ) * ((iSup f)^(1-θ) * (iSup g)^θ) := by
      rw [h'int_to_hint]
    _ = hint * ((iSup f)⁻¹^(1-θ) * (iSup f)^(1-θ)) * ((iSup g)⁻¹^θ * (iSup g)^θ) := by ring
    _ = hint * (((iSup f)^(1-θ))⁻¹ * (iSup f)^(1-θ)) * (((iSup g)^θ)⁻¹ * (iSup g)^θ) := by
      congr
      · rw [ENNReal.inv_rpow]
      rw [ENNReal.inv_rpow]
    _ = hint * 1 * 1 := by
      congr
      · exact ENNReal.inv_mul_cancel iSupf_pow_ne_zero iSupf_pow_ne_top
      exact ENNReal.inv_mul_cancel iSupg_pow_ne_zero iSupg_pow_ne_top
    _ = hint := by ring

-- Prekopa-Leindler in 1 dimension. This removes the boundedness assumption of
-- prekopa_leindler_1d_bounded using an approximation argument.
lemma prekopa_leindler_1d {θ : ℝ} {f g h : ℝ → ENNReal}
    (hθ : 0 < θ ∧ θ < 1)
    (hf_measurable : Measurable f)
    (hg_measurable : Measurable g)
    (hh_measurable : Measurable h)
    (hfgh : ∀ x y, (f x) ^ (1 - θ) * (g y) ^ θ ≤ h (x + y))
    : ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹ * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  let c : ENNReal := ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹
  let f_bounded (n : ℕ) : ℝ → ENNReal := fun x ↦ min (f x) n
  let g_bounded (n : ℕ) : ℝ → ENNReal := fun x ↦ min (g x) n
  have f_bounded_mono : Monotone f_bounded := by
    intro _ _ hab; rw [Pi.le_def]; intro x; exact min_le_min_left (f x) (by simp [hab])
  have g_bounded_mono : Monotone g_bounded := by
    intro _ _ hab; rw [Pi.le_def]; intro x; exact min_le_min_left (g x) (by simp [hab])
  have f_as_sup : ∫⁻ x, f x = ⨆ n, ∫⁻ x, f_bounded n x := calc
    _ = ∫⁻ x, ⨆ n, f_bounded n x := by congr; ext; symm; apply iSup_min_nat
    _ = _ := lintegral_iSup (by fun_prop) f_bounded_mono
  have g_as_sup : ∫⁻ x, g x = ⨆ n, ∫⁻ x, g_bounded n x := calc
    _ = ∫⁻ x, ⨆ n, g_bounded n x := by congr; ext; symm; apply iSup_min_nat
    _ = _ := lintegral_iSup (by fun_prop) g_bounded_mono
  have result_for_bounded : ∀ n m,
      c * (∫⁻ x, f_bounded n x)^(1-θ) * (∫⁻ x, g_bounded m x)^θ ≤ ∫⁻ x, h x := by
    intro n m
    apply prekopa_leindler_1d_bounded hθ (by fun_prop) (iSup_min_nat_ne_top n _)
      (by fun_prop) (iSup_min_nat_ne_top m _) hh_measurable
    intro x y
    calc
      (f_bounded n x)^(1-θ) * (g_bounded m y)^θ ≤ (f x)^(1-θ) * (g y)^θ := by
        gcongr
        · linarith
        · aesop
        · linarith
        aesop
      _ ≤ h (x + y) := hfgh x y
  calc
    c * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ
        = c * (⨆ n, ∫⁻ x, f_bounded n x)^(1-θ) * (⨆ m, ∫⁻ x, g_bounded m x)^θ := by
      rw [f_as_sup, g_as_sup]
    _ = ⨆ n, c * (∫⁻ x, f_bounded n x)^(1-θ) * (⨆ m, ∫⁻ x, g_bounded m x)^θ := by
      rw [← ENNReal.iSup_mul, ← ENNReal.mul_iSup, iSup_rpow_of_pos (by linarith)]
    _ = ⨆ n, ⨆ m, c * (∫⁻ x, f_bounded n x)^(1-θ) * (∫⁻ x, g_bounded m x)^θ := by
      congr; ext; rw [← ENNReal.mul_iSup, iSup_rpow_of_pos hθ.1]
    _ ≤ ∫⁻ x, h x := by apply iSup₂_le; exact result_for_bounded

lemma lintegral_fin1 (F : (Fin 1 → ℝ) → ENNReal) :
    ∫⁻ v : (Fin 1 → ℝ), F v = ∫⁻ x : ℝ, F (fun _ ↦ x) := by
  exact ((volume_preserving_funUnique (Fin 1) ℝ).symm _
    |>.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding F).symm

-- Append to the end of a vector
def append {d : ℕ} (x : Fin d → ℝ) (t : Fin 1 → ℝ) : Fin (d + 1) → ℝ :=
  fun i ↦ if h : i.val < d then x ⟨i.val, h⟩ else t default

lemma append_measurable {d : ℕ} (x : Fin d → ℝ) : Measurable (append x) := by
  unfold append
  apply measurable_pi_lambda
  intro
  split
  · fun_prop
  fun_prop

lemma append_measurable' {d : ℕ} (t : Fin 1 → ℝ) : Measurable (fun x : Fin d → ℝ ↦ append x t) := by
  unfold append
  apply measurable_pi_lambda
  intro
  split
  · fun_prop
  fun_prop

lemma append_linear {d : ℕ} (x1 y1 : Fin (d + 1) → ℝ) (x y : Fin 1 → ℝ)
    : append x1 x + append y1 y = append (x1 + y1) (x + y) := by
  unfold append
  aesop

-- Turn a function F : R^(d+1) → R into a function R^1 → R by fixing the first d components to x.
def fix {d : ℕ} (F : (Fin (d + 1) → ℝ) → ENNReal) (x : Fin d → ℝ) : (Fin 1 → ℝ) → ENNReal :=
  F ∘ (append x)

lemma fix_measurable {d : ℕ} {F : (Fin (d + 1) → ℝ) → ENNReal} (hF : Measurable F) (x : Fin d → ℝ)
    : Measurable (fix F x) := by
  exact hF.comp (append_measurable x)

lemma fix_apply {d : ℕ} (F : (Fin (d + 1) → ℝ) → ENNReal) (x : Fin d → ℝ) (y : Fin 1 → ℝ)
    : fix F x y = F (append x y) := by
  rfl

lemma lintegral_fix_eq_lmarginal {d : ℕ}
    (F : (Fin (d + 2) → ℝ) → ENNReal) (x1 : Fin (d + 1) → ℝ)
    : ∫⁻ y : Fin 1 → ℝ, (fix F x1) y = (∫⋯∫⁻_{⟨d+1, by simp⟩}, F) (append x1 default) := by
  have h_lmarginal_singleton := lmarginal_singleton F ⟨d+1, by simp⟩ (μ := fun _ ↦ volume)
  suffices ∫⁻ (y : ℝ), F (Function.update (append x1 default) ⟨d + 1, by simp⟩ y)
      = ∫⁻ (y : Fin 1 → ℝ), fix F x1 y by
    rw [congrFun h_lmarginal_singleton (append x1 default), this]
  rw [lintegral_fin1]
  unfold fix append Function.update
  simp_all only [Pi.default_def, eq_rec_constant, Fin.default_eq_zero, Fin.isValue, dite_eq_ite,
    Function.comp_apply]
  congr; ext; congr; ext i; split
  case e_f.isTrue => simp_all
  case e_f.isFalse h => simp [Fin.val_lt_last h]

lemma lintegral_fix_lintegral_eq_lintegral
    {d : ℕ} {f : (Fin (d + 2) → ℝ) → ENNReal} (hf_measurable : Measurable f) :
    ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : Fin 1 → ℝ), (fix f x) t
    = ∫⁻ (x : Fin (d + 2) → ℝ), f x := by
  -- This proof works by rewriting the LHS until we can use the volume preserving
  -- measurable equivalence for piFinSuccAbove in mathlib.
  -- Rewrite the integral over Fin 1 → ℝ as an integral over ℝ
  have : ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : Fin 1 → ℝ), (fix f x) t
      = ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : ℝ), f (append x (fun _ ↦ t)) := by
    congr; ext; rw [lintegral_fin1]; rfl
  rw [this]
  -- Rewrite the iterated integral ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : ℝ) ...
  -- as a single integral over ℝ × (Fin (d + 1) → ℝ). The order is swapped for compatibility with
  -- MeasurableEquiv.piFinSuccAbove.
  let equiv : (Fin (d + 2) → ℝ) ≃ᵐ ℝ × (Fin (d + 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1))
  let g : ℝ × (Fin (d + 1) → ℝ) → (Fin (d + 2) → ℝ) := fun tx ↦ (append tx.2 fun _ ↦ tx.1)
  have hg_eq_equiv_invFun : g = equiv.invFun := by aesop
  have hg_measurable : Measurable g := by rw [hg_eq_equiv_invFun]; exact equiv.measurable_invFun
  let f' : (ℝ × (Fin (d + 1) → ℝ)) → ENNReal := fun tx ↦ f (append tx.2 fun x ↦ tx.1)
  have hf'_measurable : Measurable f' := by
    apply Measurable.comp hf_measurable; unfold g at hg_measurable; exact hg_measurable
  rw [← MeasureTheory.lintegral_prod_symm' f' hf'_measurable]
  -- Clean up ∂volume.prod volume from lintegral_prod_symm'
  have : ∫⁻ (z : ℝ × (Fin (d + 1) → ℝ)), f' z ∂volume.prod volume
    = ∫⁻ (z : ℝ × (Fin (d + 1) → ℝ)), f' z := by rfl
  rw [this]
  -- Rewrite the integral over ℝ × (Fin (d + 1) → ℝ as an integral over Fin (d + 2) → ℝ
  rw [← MeasureTheory.lintegral_map hf_measurable hg_measurable]
  -- Use the fact that the equivalence is volume preserving
  congr
  rw [hg_eq_equiv_invFun]
  exact (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1))).symm.map_eq

def PLConditions (n : ℕ) (θ : ℝ) (f g h : (Fin n → ℝ) → ENNReal) : Prop :=
  0 < θ ∧ θ < 1 ∧
  Measurable f ∧ Measurable g ∧ Measurable h ∧
  (∀ x y, (f x)^(1-θ) * (g y)^θ ≤ h (x + y))

-- This is a small wrapper around prekopa_leindler_1d.
lemma prekopa_leindler_1d_fin1
    {θ : ℝ} {f g h : (Fin 1 → ℝ) → ENNReal} (hθfgh : PLConditions 1 θ f g h)
    : ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹ * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  let ⟨hθ0, hθ1, hf_measurable, hg_measurable, hh_measurable, hfgh⟩ := hθfgh
  rw [lintegral_fin1 f, lintegral_fin1 g, lintegral_fin1 h]
  exact prekopa_leindler_1d
    ⟨hθ0, hθ1⟩
    (by fun_prop)
    (by fun_prop)
    (by fun_prop)
    (fun x y ↦ hfgh (fun _ ↦ x) (fun _ ↦ y))

-- The Prekopa-Leindler inequality in arbitrary dimension, proved using induction over dimension.
theorem prekopa_leindler
    {d : ℕ} {θ : ℝ} {f g h : (Fin (d + 1) → ℝ) → ENNReal} (hθfgh : PLConditions (d + 1) θ f g h)
    : ENNReal.ofReal ((1 - θ) ^ ((d + 1) * (1 - θ)) * θ ^ ((d + 1) * θ))⁻¹
      * (∫⁻ x, f x) ^ (1 - θ) * (∫⁻ x, g x) ^ θ ≤ ∫⁻ x, h x := by
  induction d using Nat.case_strong_induction_on with
  | hz => simpa using (prekopa_leindler_1d_fin1 hθfgh)
  | hi d hd =>
  -- The goal is to prove the result for Fin (d + 2) → ℝ.
  let ⟨hθ0, hθ1, hf_measurable, hg_measurable, hh_measurable, hfgh⟩ := hθfgh
  -- The inductive hypotheses for Fin 1 → ℝ and Fin (d + 1) → ℝ
  have hyp_0 : ∀ {f g h : (Fin 1 → ℝ) → ENNReal}, PLConditions 1 θ f g h →
      ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹
      * (∫⁻ (x : Fin 1 → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin 1 → ℝ), g x)^θ
      ≤ ∫⁻ (x : Fin 1 → ℝ), h x := by
    have := hd 0
    simp_all
  have hyp_d : ∀ {f g h : (Fin (d + 1) → ℝ) → ENNReal}, PLConditions (d + 1) θ f g h →
      ENNReal.ofReal ((1-θ)^((d+1)*(1-θ)) * θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 1) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 1) → ℝ), g x)^θ
      ≤ ∫⁻ (x : Fin (d + 1) → ℝ), h x := by
    have := hd d
    simp_all
  -- F, G, H are f, g, h with the last coordinate marginalized out
  let F : (Fin (d + 1) → ℝ) → ENNReal := fun x1 ↦ ∫⁻ x, (fix f x1) x
  let G : (Fin (d + 1) → ℝ) → ENNReal := fun x1 ↦ ∫⁻ x, (fix g x1) x
  let H : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ) * ∫⁻ x, (fix h x1) x
  -- F', G', H' are F, G, H written using lmarginal, to use theorems written for lmarginal
  let F' : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ (∫⋯∫⁻_{⟨d + 1, by simp⟩}, f ∂fun _ ↦ volume) (append x1 default)
  let G' : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ (∫⋯∫⁻_{⟨d + 1, by simp⟩}, g ∂fun _ ↦ volume) (append x1 default)
  let H' : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)
      * (∫⋯∫⁻_{⟨d + 1, by simp⟩}, h ∂fun _ ↦ volume) (append x1 default)
  have h_F_eq_F' : F = F' := by unfold F F'; ext; rw [lintegral_fix_eq_lmarginal]
  have h_G_eq_G' : G = G' := by unfold G G'; ext; rw [lintegral_fix_eq_lmarginal]
  have h_H_eq_H' : H = H' := by unfold H H'; ext; rw [lintegral_fix_eq_lmarginal]
  -- Apply the inductive hypothesis to F, G, H
  have hF_measurable : Measurable F := by
    rw [h_F_eq_F']; unfold F'
    apply Measurable.fun_comp
    · apply Measurable.lmarginal; exact hf_measurable
    exact append_measurable' _
  have hG_measurable : Measurable G := by
    rw [h_G_eq_G']; unfold G'
    apply Measurable.fun_comp
    · apply Measurable.lmarginal; exact hg_measurable
    exact append_measurable' _
  have hH_measurable : Measurable H := by
    rw [h_H_eq_H']; unfold H'
    apply Measurable.fun_comp
    · fun_prop
    apply Measurable.fun_comp
    · apply Measurable.lmarginal; exact hh_measurable
    exact append_measurable' _
  have factor_pos : 0 < (1-θ)^(1-θ)*θ^θ :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) (1-θ)) (Real.rpow_pos_of_pos (by linarith) θ)
  have fix_plconditions : ∀ x1 y1 : Fin (d + 1) → ℝ,
      PLConditions 1 θ (fix f x1) (fix g y1) (fix h (x1 + y1)) := by
    intro x1 y1
    exact ⟨
      hθ0, hθ1, fix_measurable hf_measurable _, fix_measurable hg_measurable _,
      fix_measurable hh_measurable _, by
        intro x y
        rw [fix_apply, fix_apply, fix_apply]
        have h_result : f (append x1 x)^(1-θ) * g (append y1 y)^θ ≤ h (append x1 x + append y1 y) :=
          hfgh (append x1 x) (append y1 y)
        rw [append_linear x1 y1 x y] at h_result
        exact h_result
    ⟩
  have marginal_pl_condition : ∀ x1 y1 : Fin (d + 1) → ℝ,
      (F x1)^(1-θ) * (G y1)^θ ≤ H (x1 + y1) := by
    intro x1 y1
    calc
      (F x1)^(1-θ) * (G y1)^θ = 1 * (F x1)^(1-θ) * (G y1)^θ := by ring
      _ = (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹)
          * (F x1)^(1-θ) * (G y1)^θ := by
        congr
        symm
        exact ENNReal.mul_inv_cancel
          (ENNReal.ofReal_ne_zero_iff.mpr factor_pos) (Ne.symm ENNReal.top_ne_ofReal)
      _ = (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * ENNReal.ofReal ((1 - θ)^(1-θ)*θ^θ)⁻¹)
          * (F x1)^(1-θ) * (G y1)^θ := by
        congr
        rw [ENNReal.ofReal_inv_of_pos (by linarith)]
      _ = ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)
          * (ENNReal.ofReal ((1 - θ)^(1-θ)*θ^θ)⁻¹ * (F x1)^(1-θ) * (G y1)^θ) := by
        ring
      _ ≤ H (x1 + y1) := by
        rw [ENNReal.mul_le_mul_iff_right
          (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
          (by simp only [ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true])]
        exact hyp_0 (fix_plconditions x1 y1)
  have result_d : ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 1) → ℝ), F x)^(1-θ)
      * (∫⁻ (x : Fin (d + 1) → ℝ), G x)^θ
      ≤ ∫⁻ (x : Fin (d + 1) → ℝ), H x :=
    hyp_d ⟨hθ0, hθ1, hF_measurable, hG_measurable, hH_measurable, marginal_pl_condition⟩
  -- Now perform manipulations and use Fubini-Tonelli to conclude the theorem for f, g, h.
  have result_d_2 : (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹ *
      (ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) *
      (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ) ≤ ∫⁻ (x : Fin (d + 2) → ℝ), h x := by
    unfold F G H at result_d
    have extract_constant :
        ∫⁻ (x : Fin (d + 1) → ℝ), ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * ∫⁻ t, (fix h x) t
        = ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ t, (fix h x) t := by
      rw [lintegral_const_mul']
      exact Ne.symm ENNReal.top_ne_ofReal
    rw [lintegral_fix_lintegral_eq_lintegral hf_measurable,
      lintegral_fix_lintegral_eq_lintegral hg_measurable,
      extract_constant,
      lintegral_fix_lintegral_eq_lintegral hh_measurable,
      ← ENNReal.inv_mul_le_iff
        (ENNReal.ofReal_ne_zero_iff.mpr factor_pos) (Ne.symm ENNReal.top_ne_ofReal)] at result_d
    exact result_d
  have rewrite_lhs_of_result_d_2 :
      (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹ * (ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ)
      = (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹ * ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ := by ring
  have combine_consts_of_result_d_2 : (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹
      * ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹ =
      ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹ := calc
    _ = ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ)⁻¹
        * ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹ := by
      congr; exact Eq.symm (ENNReal.ofReal_inv_of_pos factor_pos)
    _ = ENNReal.ofReal (((1-θ)^(1-θ)*θ^θ)⁻¹ * ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹) :=
      Eq.symm (ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt factor_pos)))
    _ = ENNReal.ofReal (((1-θ)^(1-θ)*(1-θ)^((d+1)*(1-θ))) * (θ^θ * θ^((d+1)*θ)))⁻¹ := by grind
    _ = ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹ := by
      congr
      · exact Eq.symm <| Real.rpow_of_add_eq
          (by linarith) (ne_of_gt <| mul_pos (by linarith) (by linarith)) (by grind)
      exact Eq.symm <| Real.rpow_of_add_eq
        (by linarith) (ne_of_gt <| mul_pos (by linarith) (by linarith)) (by grind)
  have result_d_3 : ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x) ^ (1 - θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x) ^ θ ≤
      ∫⁻ (x : Fin (d + 2) → ℝ), h x := by
    rw [rewrite_lhs_of_result_d_2, combine_consts_of_result_d_2] at result_d_2
    exact result_d_2
  have rewrite_const_of_result_d_3 :
      ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹ =
      ENNReal.ofReal ((1-θ)^((↑(d+1)+1)*(1-θ))*θ^((↑(d+1)+1)*θ))⁻¹ := by
    congr 5
    · simp only [Nat.cast_add, Nat.cast_one]
      ring
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  change ENNReal.ofReal ((1-θ)^((↑(d+1)+1)*(1-θ))*θ^((↑(d+1)+1)*θ))⁻¹
    * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ
    ≤ ∫⁻ (x : Fin (d + 2) → ℝ), h x
  rw [rewrite_const_of_result_d_3] at result_d_3
  exact result_d_3

open MeasureTheory Set
open scoped Pointwise

lemma brunn_minkowski_infinite
    {d : ℕ} {A B C : Set (Fin (d + 1) → ℝ)}
    (hA : volume A = ⊤) (hB : B.Nonempty) (hABC : A + B ⊆ C)
    : (volume A)^((d:ℝ)+1)⁻¹ + (volume B)^((d:ℝ)+1)⁻¹ ≤ (volume C)^((d:ℝ)+1)⁻¹ := by
  have h_top_pow : (⊤ : ENNReal) ^ ((d : ℝ) + 1)⁻¹ = ⊤ :=
    ENNReal.top_rpow_of_pos Nat.inv_pos_of_nat
  calc
    (volume A)^((d:ℝ)+1)⁻¹ + (volume B)^((d:ℝ)+1)⁻¹ =
        (volume (A + {hB.some}))^((d:ℝ)+1)⁻¹ := by
      simp [hA, h_top_pow]
    _ ≤ (volume (A + B))^((d:ℝ)+1)⁻¹ := by gcongr; exact singleton_subset_iff.mpr hB.some_mem
    _ ≤ (volume C)^((d:ℝ)+1)⁻¹ := by gcongr

lemma brunn_minkowski_zero
    {d : ℕ} {A B C : Set (Fin (d + 1) → ℝ)}
    (hA_zero : volume A = 0) (hA_nonempty : A.Nonempty) (hABC : A + B ⊆ C)
    : (volume A)^((d:ℝ)+1)⁻¹ + (volume B)^((d:ℝ)+1)⁻¹ ≤ (volume C)^((d:ℝ)+1)⁻¹ := by
  have h_zero_pow : (0 : ENNReal) ^ ((d : ℝ) + 1)⁻¹ = 0 :=
    ENNReal.zero_rpow_of_pos Nat.inv_pos_of_nat
  rw [hA_zero, h_zero_pow, zero_add]
  gcongr 1
  calc
    volume B = volume ({hA_nonempty.some} + B) := by simp
    _ ≤ volume (A + B) := by gcongr; exact singleton_subset_iff.mpr hA_nonempty.some_mem
    _ ≤ volume C := by gcongr

-- Prekopa-Leindler for indicator functions
lemma prekopa_leindler_indicator
    {d : ℕ} {θ : ℝ} {A B : Set (Fin (d + 1) → ℝ)}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hA_measurable : MeasurableSet A) (hB_measurable : MeasurableSet B)
    (hAB_measurable : MeasurableSet (A + B))
    : ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * volume A^(1-θ) * volume B^θ ≤ volume (A + B) := by
  have : ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ x, (A.indicator fun _ ↦ (1 : ENNReal)) x)^(1-θ)
      * (∫⁻ x, (B.indicator fun _ ↦ (1 : ENNReal)) x)^θ
      ≤ ∫⁻ x, ((A + B).indicator fun _ ↦ (1 : ENNReal)) x := prekopa_leindler ⟨
    hθ0, hθ1, by measurability, by measurability, by measurability, by
    show ∀ (x y : Fin (d + 1) → ℝ),
      ((A.indicator fun _ ↦ (1 : ENNReal)) x) ^ (1 - θ)
      * ((B.indicator fun _ ↦ (1 : ENNReal)) y) ^ θ
      ≤ ((A + B).indicator fun _ ↦ (1 : ENNReal)) (x + y)
    intro x y
    unfold indicator
    simp_all only [ite_pow, ENNReal.one_rpow, sub_pos, ENNReal.zero_rpow_of_pos, mul_ite, mul_one,
      mul_zero]
    split
    · split
      · split
        · rfl
        · expose_names; exact False.elim (h_2 (add_mem_add h_1 h))
      · simp only [zero_le]
    simp only [zero_le]⟩
  simp_all  -- Rewrite the integrals of indicators as volumes

-- The Brunn-Minkowski inequality in arbitrary dimension.
theorem brunn_minkowski
    {d : ℕ} {A B : Set (Fin (d + 1) → ℝ)}
    (hA_nonempty : A.Nonempty) (hA_measurable : MeasurableSet A)
    (hB_nonempty : B.Nonempty) (hB_measurable : MeasurableSet B)
    (hAB_measurable : MeasurableSet (A + B))
    : volume A ^ ((d:ℝ)+1)⁻¹ + volume B ^ ((d:ℝ)+1)⁻¹ ≤ volume (A + B) ^ ((d:ℝ)+1)⁻¹ := by
  -- Handle the cases of 0 volume or infinite volume
  have hAB : A + B ⊆ A + B := by rfl
  by_cases hvolAinf : volume A = ⊤
  · exact brunn_minkowski_infinite hvolAinf hB_nonempty hAB
  by_cases hvolAzero : volume A = 0
  · exact brunn_minkowski_zero hvolAzero hA_nonempty hAB
  by_cases hvolBinf : volume B = ⊤
  · rw [add_comm]; nth_rw 1 [add_comm A B] at hAB
    exact brunn_minkowski_infinite hvolBinf hA_nonempty hAB
  by_cases hvolBzero : volume B = 0
  · rw [add_comm]; nth_rw 1 [add_comm A B] at hAB
    exact brunn_minkowski_zero hvolBzero hB_nonempty hAB
  -- Apply Prekopa-Leindler to the indicator functions for A, B, and A + B
  let f : (Fin (d + 1) → ℝ) → ENNReal := A.indicator fun _ ↦ 1
  let g : (Fin (d + 1) → ℝ) → ENNReal := B.indicator fun _ ↦ 1
  let h : (Fin (d + 1) → ℝ) → ENNReal := (A + B).indicator fun _ ↦ 1
  let D : ℝ := d + 1
  let va : ℝ := (volume A).toReal^D⁻¹
  let vb : ℝ := (volume B).toReal^D⁻¹
  let θ : ℝ := vb * (va + vb)⁻¹
  have h_va_pos : 0 < va := by
    apply Real.rpow_pos_of_pos; exact ENNReal.toReal_pos hvolAzero hvolAinf
  have h_vb_pos : 0 < vb := by
    apply Real.rpow_pos_of_pos; exact ENNReal.toReal_pos hvolBzero hvolBinf
  have h_va_plus_vb_pos : 0 < va + vb := by linarith
  -- We have θ ∈ (0, 1) since A and B both have nonzero and non-infinite volume.
  have hθ0 : 0 < θ := div_pos h_vb_pos (add_pos' h_va_pos h_vb_pos)
  have hθ1 : θ < 1 := (mul_inv_lt_iff₀ h_va_plus_vb_pos).mpr (by linarith)
  have h_result : ENNReal.ofReal ((1-θ)^(D*(1-θ))*θ^(D*θ))⁻¹
      * volume A^(1-θ) * volume B^θ ≤ volume (A + B) :=
    prekopa_leindler_indicator hθ0 hθ1 hA_measurable hB_measurable hAB_measurable
  -- Raise both sides to the 1/D power
  have h_result_simp : ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ)⁻¹
      * (volume A^(1-θ))^D⁻¹ * (volume B^θ)^D⁻¹ ≤ volume (A + B)^D⁻¹ := by
    have h_D_θ_expr_pos : 0 < (1-θ)^(D*(1-θ))*θ^(D*θ) := by
      apply mul_pos
      · apply Real.rpow_pos_of_pos; linarith
      apply Real.rpow_pos_of_pos hθ0
    have h_Dinv_pos : 0 < D⁻¹ := Nat.inv_pos_of_nat
    have h_Dinv_nonneg : 0 ≤ D⁻¹ := le_of_lt h_Dinv_pos
    rw [← ENNReal.rpow_le_rpow_iff h_Dinv_pos,
      ENNReal.mul_rpow_of_nonneg _ _ h_Dinv_nonneg,
      ENNReal.mul_rpow_of_nonneg _ _ h_Dinv_nonneg,
      ENNReal.ofReal_rpow_of_pos (by rw [inv_pos]; exact h_D_θ_expr_pos)] at h_result
    have : ((1-θ)^(D*(1-θ))*θ^(D*θ))⁻¹^D⁻¹ = ((1-θ)^(1-θ)*θ^θ)⁻¹ := by
      rw [Real.inv_rpow (le_of_lt h_D_θ_expr_pos),
        Real.mul_rpow
          (Real.rpow_nonneg (by linarith) (D * (1 - θ))) (Real.rpow_nonneg (le_of_lt hθ0) (D * θ)),
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (le_of_lt hθ0)]
      congr 3
      · grind
      grind
    rw [this] at h_result
    exact h_result
  -- Simplify to get the desired result
  have h_result_simp_2 : ENNReal.ofReal (va + vb) ≤ volume (A + B) ^ D⁻¹ := by
    have h_cancel_D : D⁻¹ * D = 1 := by unfold D; field_simp
    have hva : volume A = (ENNReal.ofReal va)^D := by
      rw [ENNReal.ofReal_rpow_of_pos h_va_pos, ← Real.rpow_mul ENNReal.toReal_nonneg]
      simp [h_cancel_D, hvolAinf]
    have hvb : volume B = (ENNReal.ofReal vb)^D := by
      rw [ENNReal.ofReal_rpow_of_pos h_vb_pos, ← Real.rpow_mul ENNReal.toReal_nonneg]
      simp [h_cancel_D, hvolBinf]
    have h_va_vb : 1 - vb * (va + vb)⁻¹ = va * (va + vb)⁻¹ := by grind
    have h_vapvb_inv_pos: 0 < (va + vb)⁻¹ := inv_pos.mpr h_va_plus_vb_pos
    have h_expr_nonneg : 0 ≤
        ((va*(va + vb)⁻¹)^(va*(va + vb)⁻¹) * (vb*(va + vb)⁻¹)^(vb*(va + vb)⁻¹))⁻¹ := by
      rw [inv_nonneg]
      exact mul_nonneg
        (Real.rpow_nonneg
          (mul_nonneg (le_of_lt h_va_pos) (le_of_lt h_vapvb_inv_pos)) (va * (va + vb)⁻¹))
        (Real.rpow_nonneg
          (mul_nonneg (le_of_lt h_vb_pos) (le_of_lt h_vapvb_inv_pos)) (vb * (va + vb)⁻¹))
    have h_expr_2_nonneg : 0 ≤
        ((va*(va + vb)⁻¹)^(va*(va + vb)⁻¹) * (vb*(va + vb)⁻¹)^(vb*(va + vb)⁻¹))⁻¹
        * ((va^D)^(va*(va + vb)⁻¹))^D⁻¹ := by
      apply mul_nonneg h_expr_nonneg
      apply Real.rpow_nonneg; apply Real.rpow_nonneg; apply Real.rpow_nonneg (le_of_lt h_va_pos)
    rw [hva, hvb, h_va_vb,
      ENNReal.ofReal_rpow_of_pos h_va_pos,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h_va_pos D),
      ENNReal.ofReal_rpow_of_pos
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos h_va_pos D) (va * (va + vb)⁻¹)),
      ENNReal.ofReal_rpow_of_pos h_vb_pos,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h_vb_pos D),
      ENNReal.ofReal_rpow_of_pos
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos h_vb_pos D) (vb * (va + vb)⁻¹)),
      ← ENNReal.ofReal_mul h_expr_nonneg, ← ENNReal.ofReal_mul h_expr_2_nonneg,
      mul_inv] at h_result_simp
    have : ((va^D)^(va*(va + vb)⁻¹))^D⁻¹ = va^(va*(va + vb)⁻¹) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg (le_of_lt h_va_pos) D),
        ← Real.rpow_mul (le_of_lt h_va_pos)]
      grind
    rw [this] at h_result_simp
    have : ((vb^D)^(vb*(va + vb)⁻¹))^D⁻¹ = vb^(vb*(va + vb)⁻¹) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg (le_of_lt h_vb_pos) D),
        ← Real.rpow_mul (le_of_lt h_vb_pos)]
      congr 1; unfold D; field_simp
    rw [this] at h_result_simp
    have : ((va*(va+vb)⁻¹) ^ (va*(va+vb)⁻¹))⁻¹
        = (va^(va*(va+vb)⁻¹))⁻¹ * (va+vb)^(va*(va+vb)⁻¹) := by
      rw [← Real.inv_rpow ((le_mul_inv_iff₀ h_va_plus_vb_pos).mpr (by linarith)),
        mul_inv, inv_inv,
        Real.mul_rpow (inv_nonneg.mpr (le_of_lt h_va_pos)) (le_of_lt h_va_plus_vb_pos)]
      congr
      rw [Real.inv_rpow (le_of_lt h_va_pos)]
    rw [this] at h_result_simp
    have : ((vb*(va+vb)⁻¹) ^ (vb*(va+vb)⁻¹))⁻¹
        = (vb^(vb*(va+vb)⁻¹))⁻¹ * (va+vb)^(vb*(va+vb)⁻¹) := by
      rw [← Real.inv_rpow ((le_mul_inv_iff₀ h_va_plus_vb_pos).mpr (by linarith)),
        mul_inv, inv_inv,
        Real.mul_rpow (inv_nonneg.mpr (le_of_lt h_vb_pos)) (le_of_lt h_va_plus_vb_pos)]
      congr
      rw [Real.inv_rpow (le_of_lt h_vb_pos)]
    rw [this] at h_result_simp
    have : (va^(va*(va + vb)⁻¹))⁻¹ * (va + vb)^(va*(va + vb)⁻¹)
        * ((vb^(vb*(va + vb)⁻¹))⁻¹ * (va + vb)^(vb*(va + vb)⁻¹))
        * va^(va*(va + vb)⁻¹) * vb^(vb*(va + vb)⁻¹) = va + vb := calc
      _ = ((va^(va*(va + vb)⁻¹))⁻¹ * va^(va*(va + vb)⁻¹))
          * ((vb^(vb*(va + vb)⁻¹))⁻¹ * vb^(vb*(va + vb)⁻¹))
          * ((va + vb)^(va*(va + vb)⁻¹) * (va + vb)^(vb*(va + vb)⁻¹)) := by ring
      _ = ((va + vb)^(va*(va + vb)⁻¹) * (va + vb)^(vb*(va + vb)⁻¹)) := by
        field_simp
      _ = (va + vb)^(va*(va + vb)⁻¹ + vb*(va + vb)⁻¹) := by rw [Real.rpow_add h_va_plus_vb_pos]
      _ = va + vb := by field_simp; apply Real.rpow_one
    rw [this] at h_result_simp
    exact h_result_simp
  -- Final manipulation to remove ENNReal.ofReal and .toReal
  have h_result_simp_3 : volume A^D⁻¹ + volume B^D⁻¹ ≤ volume (A + B)^D⁻¹ := by
    rw [ENNReal.ofReal_add (le_of_lt h_va_pos) (le_of_lt h_vb_pos),
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hvolAzero hvolAinf),
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hvolBzero hvolBinf),
      ENNReal.ofReal_toReal hvolAinf, ENNReal.ofReal_toReal hvolBinf] at h_result_simp_2
    exact h_result_simp_2
  exact h_result_simp_3

-- This is a wrapper around brunn_minkowski for EuclideanSpace ℝ (Fin (d + 1)).
theorem brunn_minkowski_euclideanSpace
    {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hA_nonempty : A.Nonempty) (hA_measurable : MeasurableSet A)
    (hB_nonempty : B.Nonempty) (hB_measurable : MeasurableSet B)
    (hAB_measurable : MeasurableSet (A + B))
    : volume A ^ ((d:ℝ)+1)⁻¹ + volume B ^ ((d:ℝ)+1)⁻¹ ≤ volume (A + B) ^ ((d:ℝ)+1)⁻¹ := by
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
  have h_add : e '' A + e '' B = e '' (A + B) := by
    ext
    simp only [mem_image, mem_add, exists_exists_and_eq_and]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a + b, add_mem_add ha hb, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  have h_vol : ∀ S, MeasurableSet S → volume (e '' S) = volume S := by
    intro S hS
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm.map_eq,
      Measure.map_apply (by fun_prop) hS]
    congr
    aesop
  let h_bm : volume (e '' A) ^ ((d:ℝ)+1)⁻¹ + volume (e '' B) ^ ((d:ℝ)+1)⁻¹
      ≤ volume (e '' A + e '' B) ^ ((d:ℝ)+1)⁻¹ :=
    brunn_minkowski
      (hA_nonempty.image ⇑e) (e.measurableSet_image.mpr hA_measurable)
      (hB_nonempty.image ⇑e) (e.measurableSet_image.mpr hB_measurable)
      (by rw [h_add]; exact e.measurableSet_image.mpr hAB_measurable)
  rw [h_vol _ hA_measurable, h_vol _ hB_measurable, h_add, h_vol _ hAB_measurable] at h_bm
  exact h_bm
end VibeMath.BrunnMinkowski

-- From VibeMath/MixedArea.lean

/-!
# Selecting and scaling a weighted Minkowski sum

A generator supplies the exact area after adding positive multiples of its body.
The three generators of the construction impose upper bounds on the corresponding
mixed areas. Maximizing the quadratic area polynomial on the weights simplex
produces a body attaining the common upper bound for every feasible competitor.
-/

namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563
open scoped Pointwise NNReal

abbrev Body := ConvexBody Plane
def area (P : Body) : ℝ := volume.real (P : Set Plane)

theorem area_nonneg (P : Body) : 0 ≤ area P := ENNReal.toReal_nonneg

theorem area_smul (u : ℝ≥0) (P : Body) : area (u • P) = (u : ℝ) ^ 2 * area P := by
  have h := congrArg ENNReal.toReal (Measure.addHaar_nnreal_smul volume u (P : Set Plane))
  simpa only [area, Measure.real, ConvexBody.coe_smul', ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.coe_toReal, finrank_euclideanSpace, Fintype.card_fin] using h

/-- `coeff P` is twice the mixed area of `P` and `shape`. -/
structure Generator where
  shape : Body
  coeff : Body →ₗ[ℝ≥0] ℝ
  expand (P : Body) (t : ℝ≥0) :
    area (P + t • shape) = area P + (t : ℝ) * coeff P + (t : ℝ) ^ 2 * area shape

theorem area_add (P : Body) (G : Generator) :
    area (P + G.shape) = area P + G.coeff P + area G.shape := by
  simpa using G.expand P 1

def scaled (a : ℝ≥0) (G : Generator) : Generator where
  shape := a • G.shape
  coeff := a • G.coeff
  expand P t := by
    rw [smul_smul, G.expand, area_smul]
    simp only [NNReal.coe_mul, LinearMap.smul_apply, NNReal.smul_def, smul_eq_mul]
    ring

def joined (G H : Generator) : Generator where
  shape := G.shape + H.shape
  coeff := G.coeff + H.coeff
  expand P t := by
    rw [smul_add, ← add_assoc, H.expand, G.expand, area_add G.shape H]
    rw [H.coeff.map_add, H.coeff.map_smul]
    simp only [NNReal.smul_def, smul_eq_mul, LinearMap.add_apply]
    ring

def blend (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) : Generator :=
  joined (joined (scaled (w 0) (G 0)) (scaled (w 1) (G 1))) (scaled (w 2) (G 2))

theorem blend_shape (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) :
    (blend G w).shape = ∑ i, w i • (G i).shape := by
  simp [blend, joined, scaled, Fin.sum_univ_succ, add_assoc]

theorem blend_coeff (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) (P : Body) :
    (blend G w).coeff P = ∑ i, (w i : ℝ) * (G i).coeff P := by
  simp [blend, joined, scaled, Fin.sum_univ_succ, NNReal.smul_def, add_assoc]

theorem area_polynomial (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) :
    area (blend G w).shape =
      (w 0 : ℝ) ^ 2 * area (G 0).shape + (w 1 : ℝ) ^ 2 * area (G 1).shape +
      (w 2 : ℝ) ^ 2 * area (G 2).shape +
      (w 0 : ℝ) * (w 1 : ℝ) * (G 1).coeff (G 0).shape +
      (w 0 : ℝ) * (w 2 : ℝ) * (G 2).coeff (G 0).shape +
      (w 1 : ℝ) * (w 2 : ℝ) * (G 2).coeff (G 1).shape := by
  change area (w 0 • (G 0).shape + w 1 • (G 1).shape + w 2 • (G 2).shape) = _
  rw [(G 2).expand, (G 1).expand, area_smul, (G 2).coeff.map_add]
  rw [(G 1).coeff.map_smul (w 0), (G 2).coeff.map_smul (w 0), (G 2).coeff.map_smul (w 1)]
  simp only [NNReal.smul_def, smul_eq_mul]
  ring

theorem mixed_bound (G : Generator) (P : Body) :
    2 * Real.sqrt (area P) * Real.sqrt (area G.shape) ≤ G.coeff P := by
  let S : Set Plane := P
  let U : Set Plane := G.shape
  have hs : IsCompact S := P.isCompact
  have hu : IsCompact U := G.shape.isCompact
  have hh := BrunnMinkowski.brunn_minkowski_euclideanSpace (d := 1) P.nonempty hs.measurableSet
    G.shape.nonempty hu.measurableSet (hs.add hu).measurableSet
  norm_num only [Nat.cast_one, one_add_one_eq_two] at hh
  have h := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hs.add hu).measure_lt_top.ne) hh
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hs.measure_lt_top.ne)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hu.measure_lt_top.ne)] at h
  simp only [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at h
  change Real.sqrt (area P) + Real.sqrt (area G.shape) ≤ Real.sqrt (area (P + G.shape)) at h
  have hsq := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2
  rw [Real.sq_sqrt (area_nonneg _), area_add] at hsq
  nlinarith only [hsq, Real.sq_sqrt (area_nonneg P), Real.sq_sqrt (area_nonneg G.shape)]

abbrev Weights := stdSimplex ℝ≥0 (Fin 3)

theorem weight_vertex (i : Fin 3) : Pi.single i (1 : ℝ≥0) ∈ Weights := by
  exact single_mem_stdSimplex _ _

theorem vertex_shape (G : Fin 3 → Generator) (i : Fin 3) :
    (blend G (Pi.single i 1)).shape = (G i).shape := by
  rw [blend_shape]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h]
    exact zero_smul ℝ≥0 (G j).shape
  · simp

theorem exists_max_weights (G : Fin 3 → Generator) :
    ∃ w ∈ Weights, ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape := by
  have hc : Continuous (fun w ↦ area (blend G w).shape) := by
    simp_rw [area_polynomial]
    fun_prop
  obtain ⟨w, hw, hm⟩ := (isCompact_stdSimplex ℝ≥0 (Fin 3)).exists_isMaxOn
    ⟨_, weight_vertex 0⟩ hc.continuousOn
  exact ⟨w, hw, fun _ hv ↦ hm hv⟩

private theorem derivative_nonpos {a b c : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - t) ^ 2 * a + t * (1 - t) * b + t ^ 2 * c ≤ a) :
    b ≤ 2 * a := by
  by_contra! hb
  let d := b - 2 * a
  let k := |a - b + c| + 1
  have hd : 0 < d := by dsimp [d]; linarith
  have hk : 0 < k := by dsimp [k]; positivity
  let t := min 1 (d / (2 * k))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hd (by positivity))
  have ht' : t ≤ 1 := min_le_left _ _
  have htk : t * (2 * k) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hlow : -(k) ≤ a - b + c := by dsimp [k]; linarith [neg_abs_le (a - b + c)]
  have hn : 0 < d + t * (a - b + c) := by nlinarith [mul_le_mul_of_nonneg_left hlow ht.le]
  have := mul_pos ht hn
  dsimp [d] at this
  nlinarith only [this, h t ht ht']

theorem face_bound (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape) (i : Fin 3) :
    (G i).coeff (blend G w).shape ≤ 2 * area (blend G w).shape := by
  apply derivative_nonpos (c := area (G i).shape)
  intro t ht ht'
  let a : ℝ≥0 := ⟨1 - t, by linarith⟩
  let b : ℝ≥0 := ⟨t, ht.le⟩
  let v := a • w + b • (Pi.single i (1 : ℝ≥0))
  have hv : v ∈ Weights := by
    refine ⟨fun _ ↦ zero_le, ?_⟩
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw.2, (weight_vertex i).2, mul_one]
    ext
    change 1 - t + t = 1
    ring
  have he : (blend G v).shape = a • (blend G w).shape + b • (G i).shape := by
    rw [← vertex_shape G i]
    simp only [blend_shape, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let e : Fin 3 → ℝ≥0 := Pi.single i 1
    exact (add_smul (a * w j) (b * e j) ((G j).shape)).trans (by rw [mul_smul, mul_smul])
  have h := hm v hv
  rw [he, (G i).expand, area_smul, map_smul] at h
  change (1 - t) ^ 2 * area (blend G w).shape + t * ((1 - t) * (G i).coeff (blend G w).shape) +
    t ^ 2 * area (G i).shape ≤ _ at h
  linarith only [h]

/-- The scaled Minkowski sum satisfies all three constraints and dominates every feasible body. -/
theorem weighted_optimal (G : Fin 3 → Generator) {A : ℝ} (hA : 0 < A)
    (w : Fin 3 → ℝ≥0) (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape)
    (hW : 0 < area (blend G w).shape) :
    let W := (blend G w).shape
    let a : ℝ≥0 := ⟨A / area W, div_nonneg hA.le hW.le⟩
    (∀ i, (G i).coeff (a • W) ≤ 2 * A) ∧ area (a • W) = A ^ 2 / area W ∧
      ∀ P : Body, (∀ i, (G i).coeff P ≤ 2 * A) → area P ≤ area (a • W) := by
  intro W a
  have ha : (a : ℝ) * area W = A := div_mul_cancel₀ _ hW.ne'
  have har : area (a • W) = A ^ 2 / area W := by
    rw [area_smul]
    change (A / area W) ^ 2 * area W = _
    field_simp
  refine ⟨fun i ↦ ?_, har, fun P hp ↦ ?_⟩
  · rw [map_smul, NNReal.smul_def, smul_eq_mul]
    have hb : (G i).coeff W ≤ 2 * area W := face_bound G w hw hm i
    calc
      _ ≤ (a : ℝ) * (2 * area W) := mul_le_mul_of_nonneg_left hb a.property
      _ = 2 * ((a : ℝ) * area W) := by ring
      _ = 2 * A := by rw [ha]
  · have hav : (blend G w).coeff P ≤ 2 * A := by
      rw [blend_coeff]
      calc
        _ ≤ ∑ i, (w i : ℝ) * (2 * A) :=
          Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hp i) (w i).property)
        _ = 2 * A := by rw [← Finset.sum_mul, ← NNReal.coe_sum, hw.2]; simp
    have low := (mixed_bound (blend G w) P).trans hav
    change 2 * Real.sqrt (area P) * Real.sqrt (area W) ≤ 2 * A at low
    have hs : Real.sqrt (area P) * Real.sqrt (area W) ≤ A := by linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hs 2
    rw [mul_pow, Real.sq_sqrt (area_nonneg _), Real.sq_sqrt hW.le] at hsq
    exact har ▸ (le_div_iff₀ hW).mpr hsq

end
end VibeMath.MixedArea

-- From VibeMath/FaceSystems.lean

/-!
# The seven stationary systems for the weights

The extra coordinate `none` stores the common row value. Keeping rows for the
inactive coordinates (as unit rows) makes all of the systems the same size.
-/

namespace VibeMath.MixedArea
noncomputable section
open scoped NNReal Pointwise Matrix

abbrev Gram := Matrix (Fin 3) (Fin 3) ℝ

def gram (G : Fin 3 → Generator) : Gram :=
  Matrix.of fun i j ↦ (G i).coeff (G j).shape

theorem coeff_symm (G H : Generator) : G.coeff H.shape = H.coeff G.shape := by
  have h := area_add G.shape H
  rw [add_comm G.shape, area_add H.shape G] at h
  linarith

theorem coeff_self (G : Generator) : G.coeff G.shape = 2 * area G.shape := by
  have h := area_smul (1 + 1) G.shape
  rw [add_smul (1 : ℝ≥0) 1 G.shape, one_smul, area_add G.shape G] at h
  norm_num at h
  linarith

theorem gram_symm (G : Fin 3 → Generator) : (gram G).IsSymm :=
  Matrix.ext fun _ _ ↦ coeff_symm _ _

def realWeights (w : Fin 3 → ℝ≥0) (i : Fin 3) : ℝ := w i

theorem realWeights_sum {w : Fin 3 → ℝ≥0} (hw : w ∈ Weights) : ∑ i, realWeights w i = 1 := by
  simp only [realWeights, ← NNReal.coe_sum, hw.2, NNReal.coe_one]

theorem gram_row (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) (i : Fin 3) :
    (gram G *ᵥ realWeights w) i = (G i).coeff (blend G w).shape := by
  rw [blend_shape, map_sum, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, NNReal.smul_def, smul_eq_mul]
  exact mul_comm _ _

theorem gram_area (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) :
    ∑ i, realWeights w i * (gram G *ᵥ realWeights w) i = 2 * area (blend G w).shape := by
  rw [← coeff_self (blend G w), blend_coeff]
  simp only [gram_row, realWeights]

/-- The support of a weight vector, excluding zero entries. -/
def active (w : Fin 3 → ℝ≥0) : Finset (Fin 3) :=
  Finset.univ.filter fun i ↦ 0 < realWeights w i

@[simp] theorem mem_active {w : Fin 3 → ℝ≥0} {i : Fin 3} :
    i ∈ active w ↔ 0 < realWeights w i := by simp [active]

theorem inactive {w : Fin 3 → ℝ≥0} {i : Fin 3} (h : i ∉ active w) : realWeights w i = 0 :=
  le_antisymm (not_lt.mp (mt mem_active.mpr h)) (w i).property

theorem active_nonempty {w : Fin 3 → ℝ≥0} (hw : w ∈ Weights) : (active w).Nonempty := by
  by_contra h
  have hz : ∑ i, realWeights w i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ inactive (fun hi ↦ h ⟨i, hi⟩)
  rw [realWeights_sum hw] at hz
  exact one_ne_zero hz

/-- The derivative inequalities are equalities on the support. -/
theorem stationary (G : Fin 3 → Generator) {w : Fin 3 → ℝ≥0} (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape) :
    ∀ i ∈ active w, (gram G *ᵥ realWeights w) i = 2 * area (blend G w).shape := by
  let c := 2 * area (blend G w).shape
  let r := gram G *ᵥ realWeights w
  have hn : ∀ i ∈ Finset.univ, 0 ≤ realWeights w i * (c - r i) := by
    intro i _
    exact mul_nonneg (w i).property (sub_nonneg.mpr
      ((gram_row G w i).trans_le (face_bound G w hw hm i)))
  have hz : ∑ i, realWeights w i * (c - r i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, realWeights_sum hw,
      one_mul, r, gram_area, c, sub_self]
  intro i hi
  have h := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mem_active.mp hi).ne')).symm

namespace Faces

abbrev Face := Finset (Fin 3)
def faces : Finset Face := Finset.univ.erase ∅

theorem faces_card : faces.card = 7 := by decide

@[simp] theorem mem_faces {I : Face} : I ∈ faces ↔ I.Nonempty := by
  simp [faces, Finset.nonempty_iff_ne_empty]

abbrev Index := Option (Fin 3)
abbrev Vector := Index → ℝ

def system (D : Gram) (I : Face) : Matrix Index Index ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | none, none => 0
    | none, some _ => 1
    | some i, none => if i ∈ I then -1 else 0
    | some i, some j => if i ∈ I then D i j else if i = j then 1 else 0

def rhs (b : ℝ) : Vector
  | none => b
  | some _ => 0

def coords (y : Vector) (i : Fin 3) : ℝ := y (some i)

def extend (x : Fin 3 → ℝ) (c : ℝ) : Vector
  | none => c
  | some i => x i

/-- The augmented system expresses both stationarity and the sum constraint.
Setting the right hand side to zero describes kernel perturbations. -/
theorem system_iff (D : Gram) (I : Face) (y : Vector) (b : ℝ) :
    system D I *ᵥ y = rhs b ↔
      ∑ i, coords y i = b ∧ (∀ i ∈ I, (D *ᵥ coords y) i = y none) ∧
        ∀ i ∉ I, coords y i = 0 := by
  have h0 : (system D I *ᵥ y) none = ∑ i, coords y i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, system, coords]
  have h1 (i : Fin 3) (hi : i ∈ I) :
      (system D I *ᵥ y) (some i) = -y none + (D *ᵥ coords y) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, system, coords, hi]
  have h2 (i : Fin 3) (hi : i ∉ I) : (system D I *ᵥ y) (some i) = coords y i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, system, coords, hi, ite_mul]
  constructor
  · intro h
    refine ⟨h0.symm.trans (congrFun h none), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have e : -y none + (D *ᵥ coords y) i = 0 :=
        (h1 i hi).symm.trans (congrFun h (some i))
      exact (neg_add_eq_zero.mp e).symm
    · exact (h2 i hi).symm.trans (congrFun h (some i))
  · rintro ⟨hb, hr, hz⟩
    funext i
    cases i with
    | none => exact h0.trans hb
    | some i =>
      by_cases hi : i ∈ I
      · rw [h1 i hi, hr i hi, neg_add_cancel]
        rfl
      · exact (h2 i hi).trans (hz i hi)

def solution (D : Gram) (I : Face) : Vector := (system D I)⁻¹ *ᵥ rhs 1

def Retained (D : Gram) (I : Face) : Prop :=
  (system D I).det ≠ 0 ∧ ∀ i, 0 ≤ coords (solution D I) i

theorem solve {D : Gram} {I : Face} (h : (system D I).det ≠ 0) :
    system D I *ᵥ solution D I = rhs 1 := by
  rw [solution, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

theorem solution_eq {D : Gram} {I : Face} (h : (system D I).det ≠ 0) {y : Vector}
    (hy : system D I *ᵥ y = rhs 1) : solution D I = y := by
  rw [solution, ← hy, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

end Faces
end
end VibeMath.MixedArea

-- From VibeMath/WeightSolver.lean

/-!
# Finite maximization on the weights simplex

A singular stationary face admits a perturbation to a smaller face with the
same area. Thus one of the seven nonsingular, nonnegative candidates attains
the maximum. Ties, coincident generators and segment generators are allowed.
-/

namespace VibeMath.MixedArea.Faces
noncomputable section
open scoped NNReal Pointwise Matrix

variable {G : Fin 3 → Generator} {w : Fin 3 → ℝ≥0}

private lemma sum_rows {D : Gram} {I : Face} {x y : Fin 3 → ℝ} {c : ℝ}
    (hx : ∀ i ∉ I, x i = 0) (hy : ∀ i ∈ I, (D *ᵥ y) i = c) :
    x ⬝ᵥ D *ᵥ y = (∑ i, x i) * c := by
  rw [dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · rw [hy i hi]
  · rw [hx i hi, zero_mul, zero_mul]

theorem stationary_area {I : Face} {c : ℝ} (hw : w ∈ Weights)
    (hz : ∀ i ∉ I, realWeights w i = 0)
    (hr : ∀ i ∈ I, (gram G *ᵥ realWeights w) i = c) :
    2 * area (blend G w).shape = c := by
  rw [← gram_area]
  exact (sum_rows hz hr).trans (by rw [realWeights_sum hw, one_mul])

private theorem perturbation (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape)
    (hs : (system (gram G) (active w)).det = 0) :
    ∃ v : Fin 3 → ℝ, (∑ i, v i) = 0 ∧ (∃ i, v i < 0) ∧
      (∀ i ∉ active w, v i = 0) ∧ ∀ i ∈ active w, (gram G *ᵥ v) i = 0 := by
  obtain ⟨y, hy, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  have hy0 : rhs 0 = 0 := by funext i; cases i <;> rfl
  obtain ⟨hsum, hr, hz⟩ := (system_iff _ _ y 0).mp (he.trans hy0.symm)
  have hsym := Matrix.dotProduct_transpose_mulVec (gram G) (realWeights w) (coords y)
  rw [gram_symm G, sum_rows (fun _ h ↦ inactive h) hr,
    sum_rows hz (stationary G hw hm), realWeights_sum hw, hsum, one_mul, zero_mul] at hsym
  refine ⟨coords y, hsum, ?_, hz, fun i hi ↦ (hr i hi).trans hsym⟩
  by_contra! hn
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hn i)).mp hsum
  apply hy
  funext i
  cases i with
  | none => exact hsym
  | some i => exact h i (Finset.mem_univ i)

/-- Move in the kernel until a positive coordinate first reaches zero. -/
private theorem shrink (hw : w ∈ Weights) {v : Fin 3 → ℝ} (hsum : ∑ i, v i = 0)
    (hn : ∃ i, v i < 0) (hz : ∀ i ∉ active w, v i = 0) :
    ∃ (z : Fin 3 → ℝ≥0) (t : ℝ), z ∈ Weights ∧ active z ⊂ active w ∧
      realWeights z = realWeights w + t • v := by
  let J := Finset.univ.filter fun i ↦ v i < 0
  have hj (i) : i ∈ J ↔ v i < 0 := by simp [J]
  obtain ⟨i, hi⟩ := hn
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image J (fun j ↦ realWeights w j / -v j)
    ⟨i, (hj i).mpr hi⟩
  have hk' := (hj k).mp hk
  have hkw : k ∈ active w := by
    by_contra hk0
    exact hk'.ne (hz k hk0)
  let t := realWeights w k / -v k
  have ht : 0 < t := div_pos (mem_active.mp hkw) (neg_pos.mpr hk')
  let x := realWeights w + t • v
  have hx (j) : 0 ≤ x j := by
    change 0 ≤ realWeights w j + t * v j
    rcases lt_or_ge (v j) 0 with h|h
    · have hb : t * -v j ≤ realWeights w j :=
        (le_div_iff₀ (neg_pos.mpr h)).mp (hmin j ((hj j).mpr h))
      linarith
    · exact add_nonneg (w j).property (mul_nonneg ht.le h)
  let z : Fin 3 → ℝ≥0 := fun j ↦ ⟨x j, hx j⟩
  have hsub : active z ⊆ active w := by
    intro j hjz
    by_contra hjw
    have h : 0 < realWeights w j + t * v j := mem_active.mp hjz
    simp [inactive hjw, hz j hjw] at h
  refine ⟨z, t, ⟨fun _ ↦ zero_le, ?_⟩, (Finset.ssubset_iff_of_subset hsub).mpr ⟨k, hkw, ?_⟩, rfl⟩
  · apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    change ∑ j, x j = 1
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, realWeights_sum hw, mul_zero, add_zero]
  · intro hkz
    have hkx : 0 < realWeights w k + t * v k := mem_active.mp hkz
    have h : t * -v k = realWeights w k := div_mul_cancel₀ _ (neg_ne_zero.mpr hk'.ne)
    linarith

theorem singular_reduction (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape)
    (hs : (system (gram G) (active w)).det = 0) :
    ∃ z ∈ Weights, active z ⊂ active w ∧ area (blend G z).shape = area (blend G w).shape := by
  obtain ⟨v, hsum, hn, hz, hr⟩ := perturbation hw hm hs
  obtain ⟨z, t, hwz, hsub, he⟩ := shrink hw hsum hn hz
  refine ⟨z, hwz, hsub, mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ?_⟩
  apply stationary_area (I := active w) hwz
  · exact fun _ hi ↦ inactive (fun hi' ↦ hi (hsub.1 hi'))
  · intro i hi
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, hr i hi,
      smul_zero, add_zero, stationary G hw hm i hi]

/-- A maximizer with the fewest positive weights has a nonsingular system. -/
theorem nonsingular_max (G : Fin 3 → Generator) :
    ∃ w ∈ Weights, (∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape) ∧
      (system (gram G) (active w)).det ≠ 0 := by
  classical
  let P := fun n ↦ ∃ w ∈ Weights, (active w).card = n ∧
    ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape
  have h : ∃ n, P n := by
    obtain ⟨w, hw, hm⟩ := exists_max_weights G
    exact ⟨_, w, hw, rfl, hm⟩
  obtain ⟨w, hw, hc, hm⟩ := Nat.find_spec h
  refine ⟨w, hw, hm, fun hs ↦ ?_⟩
  obtain ⟨z, hz, hsub, he⟩ := singular_reduction hw hm hs
  have hp : P (active z).card := ⟨z, hz, rfl, fun v hv ↦ (hm v hv).trans_eq he.symm⟩
  exact (Finset.card_lt_card hsub).not_ge (hc.trans_le (Nat.find_min' h hp))

def weightsOf (D : Gram) (I : Face) (i : Fin 3) := (coords (solution D I) i).toNNReal

def score (D : Gram) (I : Face) : ℝ := solution D I none

theorem retained_spec {I : Face} (h : Retained (gram G) I) :
    weightsOf (gram G) I ∈ Weights ∧
      2 * area (blend G (weightsOf (gram G) I)).shape = score (gram G) I := by
  obtain ⟨hs, hr, hz⟩ := (system_iff _ _ _ 1).mp (solve h.1)
  have hcoe : realWeights (weightsOf (gram G) I) = coords (solution (gram G) I) :=
    funext fun i ↦ Real.coe_toNNReal _ (h.2 i)
  have hw : weightsOf (gram G) I ∈ Weights := by
    refine ⟨fun _ ↦ zero_le, NNReal.coe_injective ?_⟩
    rw [NNReal.coe_sum, NNReal.coe_one]
    change ∑ i, realWeights (weightsOf (gram G) I) i = 1
    rw [hcoe, hs]
  exact ⟨hw, stationary_area (I := I) hw (by rwa [hcoe]) (by rw [hcoe]; exact hr)⟩

/-- At least one retained value dominates twice the area for *all* simplex weights. -/
theorem retained_max (G : Fin 3 → Generator) :
    ∃ I ∈ faces, Retained (gram G) I ∧
      ∀ v ∈ Weights, 2 * area (blend G v).shape ≤ score (gram G) I := by
  obtain ⟨w, hw, hm, hn⟩ := nonsingular_max G
  have hy : solution (gram G) (active w) =
      extend (realWeights w) (2 * area (blend G w).shape) := by
    apply solution_eq hn
    exact (system_iff _ _ _ _).mpr
      ⟨realWeights_sum hw, stationary G hw hm, fun _ h ↦ inactive h⟩
  refine ⟨active w, mem_faces.mpr (active_nonempty hw), ⟨hn, ?_⟩, ?_⟩
  · rw [hy]
    exact fun i ↦ (w i).property
  · rw [score, hy]
    exact fun v hv ↦ mul_le_mul_of_nonneg_left (hm v hv) (by norm_num)

instance (D : Gram) : DecidablePred (Retained D) :=
  fun _ ↦ by unfold Retained; infer_instance

def retained (D : Gram) := faces.filter (Retained D)

theorem retained_nonempty (G : Fin 3 → Generator) : (retained (gram G)).Nonempty := by
  obtain ⟨I, hI, hr, _⟩ := retained_max G
  exact ⟨I, Finset.mem_filter.mpr ⟨hI, hr⟩⟩

/-- Compare the common row values of the nonsingular, nonnegative candidates. -/
def winner (G : Fin 3 → Generator) : Face :=
  (Finset.exists_max_image _ (score (gram G)) (retained_nonempty G)).choose

theorem winner_spec (G : Fin 3 → Generator) :
    winner G ∈ retained (gram G) ∧
      ∀ I ∈ retained (gram G), score (gram G) I ≤ score (gram G) (winner G) :=
  (Finset.exists_max_image _ (score (gram G)) (retained_nonempty G)).choose_spec

def bestWeights (G : Fin 3 → Generator) := weightsOf (gram G) (winner G)

theorem bestWeights_max (G : Fin 3 → Generator) :
    bestWeights G ∈ Weights ∧
      ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G (bestWeights G)).shape := by
  obtain ⟨hw, he⟩ := retained_spec (Finset.mem_filter.mp (winner_spec G).1).2
  obtain ⟨I, hI, hr, hm⟩ := retained_max G
  refine ⟨hw, fun v hv ↦ ?_⟩
  have hb := (hm v hv).trans ((winner_spec G).2 I (Finset.mem_filter.mpr ⟨hI, hr⟩))
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp (hb.trans_eq he.symm)

/-- A bound on all seven retained scores is equivalent to a bound on the continuous problem. -/
theorem upper_iff (G : Fin 3 → Generator) (b : ℝ) :
    (∀ I ∈ faces, Retained (gram G) I → score (gram G) I ≤ b) ↔
      (∀ v ∈ Weights, 2 * area (blend G v).shape ≤ b) := by
  constructor
  · intro h v hv
    obtain ⟨I, hI, hr, hm⟩ := retained_max G
    exact (hm v hv).trans (h I hI hr)
  · intro h I _ hr
    obtain ⟨hw, he⟩ := retained_spec hr
    exact he.symm.trans_le (h _ hw)

end
end VibeMath.MixedArea.Faces

-- From VibeMath/MatrixTests.lean

/-!
# Polynomial tests for the stationary systems

The determinant and Cramer numerators are polynomial expressions. The bound
test is an implication for every nonempty face, so singular faces contribute
no constraints and ties are preserved.
-/

noncomputable section
namespace VibeMath.Algebraic.Formula
variable {R Z ι : Type*} [CommRing R] {ρ : Z → R →+* ℝ} [Fintype ι] [DecidableEq ι]
  {M : Z → Matrix ι ι ℝ}

def determinant (h : ∀ i j, Formula ρ (fun z ↦ M z i j)) :
    Formula ρ (fun z ↦ (M z).det) := by
  let H (σ : Equiv.Perm ι) := (int ρ (Equiv.Perm.sign σ : ℤ)).mul
    (prod (fun i ↦ h (σ i) i))
  exact (sum H).congr (fun z ↦ (Matrix.det_apply' _).symm)

def cofactor (h : ∀ i j, Formula ρ (fun z ↦ M z i j)) (i j : ι) :
    Formula ρ (fun z ↦ (M z).adjugate i j) := by
  let N (z : Z) := (M z).updateRow j (Pi.single i 1)
  have hN (a b) : Formula ρ (fun z ↦ N z a b) := by
    by_cases ha : a = j
    · by_cases hb : b = i
      · exact (one ρ).congr (by simp [N, ha, hb])
      · exact (zero ρ).congr (by simp [N, ha, Pi.single_eq_of_ne hb])
    · exact (h a b).congr (by simp [N, ha])
  exact (determinant hN).congr fun z ↦ (Matrix.adjugate_apply _ _ _).symm

def inverse [DecidableEq R] (h : ∀ i j, Formula ρ (fun z ↦ M z i j)) (i j : ι) :
    Formula ρ (fun z ↦ (M z)⁻¹ i j) :=
  ((determinant h).inv.mul (cofactor h i j)).congr fun z ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]

end VibeMath.Algebraic.Formula

namespace VibeMath.MixedArea.Faces
open VibeMath.Algebraic
variable {R Z : Type*} [CommRing R] {ρ : Z → R →+* ℝ} {D : Z → Gram}

def systemFormula (h : ∀ i j, Formula ρ (fun z ↦ D z i j)) (I : Face) (i j : Index) :
    Formula ρ (fun z ↦ system (D z) I i j) := by
  cases i with
  | none =>
    cases j with
    | none => exact Formula.zero ρ
    | some _ => exact Formula.one ρ
  | some a =>
    cases j with
    | none =>
      by_cases ha : a ∈ I
      · exact (Formula.one ρ).neg.congr (by simp [system, ha])
      · exact (Formula.zero ρ).congr (by simp [system, ha])
    | some b =>
      by_cases ha : a ∈ I
      · exact (h a b).congr (by simp [system, ha])
      · by_cases hb : a = b
        · exact (Formula.one ρ).congr (by subst b; simp [system, ha])
        · exact (Formula.zero ρ).congr (by simp [system, ha, hb])

theorem solution_entry (M : Gram) (I : Face) (i : Index) :
    solution M I i = (system M I)⁻¹ i none := by
  have hrhs : rhs 1 = Pi.single none 1 := by
    funext j
    cases j <;> simp [rhs]
  rw [solution, hrhs, Matrix.mulVec_single_one]
  rfl

variable [DecidableEq R]

def solutionFormula (h : ∀ i j, Formula ρ (fun z ↦ D z i j)) (I : Face) (i : Index) :
    Formula ρ (fun z ↦ solution (D z) I i) :=
  (Formula.inverse (systemFormula h I) i none).congr fun _ ↦ (solution_entry _ _ _).symm

def testRetained (h : ∀ i j, Formula ρ (fun z ↦ D z i j)) (I : Face) :
    Decision ρ (fun z ↦ Retained (D z) I) :=
  (Formula.determinant (systemFormula h I)).neZero.and
    (Decision.all (fun i ↦ (solutionFormula h I (some i)).nonneg))

def testBound {v : Z → ℝ} (h : ∀ i j, Formula ρ (fun z ↦ D z i j)) (hv : Formula ρ v) :
    Decision ρ (fun z ↦ ∀ I ∈ faces, Retained (D z) I → score (D z) I ≤ v z) :=
  Decision.allIn faces fun I ↦ (testRetained h I).imp ((solutionFormula h I none).le hv)

end VibeMath.MixedArea.Faces
end

-- From VibeMath/TriangleSum.lean

/-!
# Area after Minkowski addition of a triangle

Enclose a convex body in the smallest translate of a positive multiple of the
coordinate triangle. It touches all three sides. Adding another coordinate triangle
translates each of the three missing corner regions and preserves their areas.
-/

namespace VibeMath.TriangleSum
noncomputable section
open Set MeasureTheory
open scoped Pointwise

/-- Barycentric coordinates with sum `b`, without dividing by `b`. -/
def coord (b : ℝ) (p : XY) : Fin 3 → ℝ := ![b - p.1 - p.2, p.1, p.2]

def tri (b : ℝ) : Set XY := {p | ∀ i, 0 ≤ coord b p i}

def vertex (i : Fin 3) : XY := ![(0, 0), (1, 0), (0, 1)] i

lemma coord_continuous (b : ℝ) (i : Fin 3) : Continuous (fun p ↦ coord b p i) := by
  fin_cases i <;> dsimp [coord] <;> fun_prop

lemma coord_le_convex (b r : ℝ) (i : Fin 3) : Convex ℝ {x : XY | coord b x i ≤ r} := by
  fin_cases i
  · convert hp_convex (-1) (-1) (r - b) using 1
    ext x
    simp [coord, hp]
    grind
  · exact (convex_Iic r).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  · exact (convex_Iic r).linear_preimage (LinearMap.snd ℝ ℝ ℝ)

lemma tri_mem (b : ℝ) (p : XY) : p ∈ tri b ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ b := by
  change (∀ i, 0 ≤ coord b p i) ↔ _
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [coord]; grind

lemma tri_compact (b : ℝ) : IsCompact (tri b) := by
  apply compact_of_box (a := 0) (b := b) (c := 0) (e := b)
  · change IsClosed {p : XY | ∀ i, 0 ≤ coord b p i}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (coord_continuous b i)
  · intro z hz
    have := (tri_mem b z).1 hz
    exact ⟨⟨this.1, by linarith [this.2.1, this.2.2]⟩, ⟨this.2.1, by linarith [this.1, this.2.2]⟩⟩

lemma area_tri {b : ℝ} (hb : 0 ≤ b) : volume.real (tri b) = b^2 / 2 := by
  have ht (z : XY) (hz : z ∈ tri b) : z.2 ∈ Icc 0 b := by
    obtain ⟨h₁, h₂, h₃⟩ := (tri_mem b z).1 hz
    exact ⟨h₂, by linarith⟩
  have hlen (y : ℝ) (hy : y ∈ Icc 0 b) :
      lengthAt (Prod.swap ⁻¹' tri b) y = (-1) * y + b := by
    rw [length_eq (lo := 0) (hi := b - y) (by linarith [hy.2]) (fun x ↦ ?_)]
    · ring
    · rw [tri_mem]
      simp only [hy.1, true_and]
      grind
  rw [area_one (tri_compact b) hb ht hlen]
  ring

private lemma triple {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (b : ℝ) (p : XY) : coord b p i + coord b p j + coord b p k = b := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [coord] <;> ring

private lemma exhaust : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by decide

private lemma third : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide

private lemma four_sets (F : Fin 4 → Set XY) (hc : ∀ i, Convex ℝ (F i))
    (ht : ∀ i, ∃ x, ∀ j, j ≠ i → x ∈ F j) : ∃ x, ∀ i, x ∈ F i := by
  have hd : Module.finrank ℝ XY = 2 := by simp [XY, Module.finrank_prod]
  have h := Convex.helly_theorem (F := F) (s := Finset.univ)
    (by rw [hd]; decide) (fun i _ ↦ hc i) (by
      intro I _ hI
      have hn : ∃ i, i ∉ I := by
        by_contra! hall
        have hu : I = Finset.univ := Finset.eq_univ_of_forall hall
        simp [hu, hd] at hI
      obtain ⟨i, hi⟩ := hn
      obtain ⟨x, hx⟩ := ht i
      exact ⟨x, mem_iInter₂.mpr fun j hj ↦ hx j (fun e ↦ hi (e ▸ hj))⟩)
  simpa using h

/-- At corner `i` the coordinates on the other two facets constrain a point of `C`. -/
def fitsCorner (C : Set XY) (b B : ℝ) (z : XY) (i : Fin 3) : Prop :=
  ∃ p ∈ C, ∀ j, j ≠ i → coord b p j ≤ coord B z j

private theorem add_iff {C : Set XY} (hc : Convex ℝ C) {b t : ℝ} (ht : 0 ≤ t) (z : XY) :
    z ∈ C + tri t ↔ ∀ i, fitsCorner C b (b + t) z i := by
  have dominates (p : XY) : z - p ∈ tri t ↔ ∀ i, coord b p i ≤ coord (b + t) z i := by
    rw [tri_mem]
    simp [Fin.forall_fin_succ, coord]
    grind
  constructor
  · rintro ⟨p, hp, w, hw, rfl⟩ i
    exact ⟨p, hp, fun j _ ↦ (dominates p).mp (by simpa using hw) j⟩
  · intro H
    let F : Fin 4 → Set XY := Fin.cases C (fun j ↦ {p | coord b p j ≤ coord (b + t) z j})
    obtain ⟨p, hp⟩ := four_sets F (Fin.cases hc fun j ↦ coord_le_convex _ _ j) (by
      refine Fin.cases ?_ ?_
      · refine ⟨z, Fin.cases (fun hn ↦ (hn rfl).elim) ?_⟩
        intro j _
        change coord b z j ≤ coord (b + t) z j
        fin_cases j <;> simp [coord]
        linarith
      · intro i
        obtain ⟨q, hq, h⟩ := H i
        exact ⟨q, Fin.cases (fun _ ↦ hq) (fun j hji ↦ h j (fun e ↦ hji (congrArg Fin.succ e)))⟩)
    exact ⟨p, hp 0, z - p, (dominates p).2 (fun i ↦ hp i.succ), by abel_nf⟩

structure Enclosed (C : Set XY) (b : ℝ) : Prop where
  inside : C ⊆ tri b
  touches : ∀ i, ∃ p ∈ C, coord b p i = 0

private lemma missing_pair {C : Set XY} {b B : ℝ} {z : XY} {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h : ¬ fitsCorner C b B z i)
    {p : XY} (hp : p ∈ C) (hj : coord b p j ≤ coord B z j) : coord B z k < coord b p k := by
  by_contra! hk
  apply h
  refine ⟨p, hp, fun l hl ↦ ?_⟩
  rcases exhaust i j k ij ik jk l with e|e|e
  · exact (hl e).elim
  · exact e ▸ hj
  · exact e ▸ hk

private lemma at_level {C : Set XY} {b B : ℝ} {z : XY} {i j k : Fin 3}
    (hc : Convex ℝ C) (H : Enclosed C b) (hz : z ∈ tri B)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h : ¬ fitsCorner C b B z i) :
    ∃ p ∈ C, coord b p j = coord B z j := by
  obtain ⟨a, ha, ea⟩ := H.touches j
  obtain ⟨c, hcx, ec⟩ := H.touches k
  have high := missing_pair ik ij jk.symm h hcx (ec ▸ hz k)
  exact (hc.isPreconnected.image _ (coord_continuous b j).continuousOn).Icc_subset
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hcx) ⟨ea ▸ hz j, high.le⟩

def pocket (C : Set XY) (b B : ℝ) (i : Fin 3) :=
  {z | z ∈ tri B ∧ ¬ fitsCorner C b B z i}

private lemma pockets_disjoint {C : Set XY} {b B : ℝ} (hc : Convex ℝ C) (H : Enclosed C b)
    (hb : b ≤ B) : Pairwise (Function.onFun Disjoint (pocket C b B)) := by
  intro i j ij
  change Disjoint (pocket C b B i) (pocket C b B j)
  rw [disjoint_left]
  intro z hi hj
  obtain ⟨k, ki, kj⟩ := third i j
  obtain ⟨p, hp, e⟩ := at_level hc H hi.1 ki.symm ij kj hi.2
  have h₁ := missing_pair ki.symm ij kj hi.2 hp e.le
  have h₂ := missing_pair kj.symm ij.symm ki hj.2 hp e.le
  linarith [triple ij ki.symm kj.symm b p, triple ij ki.symm kj.symm B z]

private lemma room {C : Set XY} {b B : ℝ} (hc : Convex ℝ C) (H : Enclosed C b)
    {i : Fin 3} {z : XY} (hz : z ∈ pocket C b B i) : B - b ≤ coord B z i := by
  obtain ⟨j, ji, -⟩ := third i i
  obtain ⟨k, ki, kj⟩ := third i j
  obtain ⟨p, hp, e⟩ := at_level hc H hz.1 ji.symm ki.symm kj.symm hz.2
  have h := missing_pair ji.symm ki.symm kj.symm hz.2 hp e.le
  linarith [H.inside hp i, triple ji.symm ki.symm kj.symm b p, triple ji.symm ki.symm kj.symm B z]

private lemma closed_corner {C : Set XY} (hC : IsCompact C) (b B : ℝ) (i : Fin 3) :
    IsClosed {z | fitsCorner C b B z i} := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let relation : Set (XY × C) := {v | ∀ j, j ≠ i → coord b v.2.val j ≤ coord B v.1 j}
  have closed : IsClosed relation := by
    simp only [relation, ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_le
      ((coord_continuous b j).comp (continuous_subtype_val.comp continuous_snd))
      ((coord_continuous B j).comp continuous_fst)
  convert isClosedMap_fst_of_compactSpace relation closed using 1
  ext z
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨(z, ⟨x, hx⟩), h, rfl⟩
  · rintro ⟨⟨_, ⟨x, hx⟩⟩, h, rfl⟩
    exact ⟨x, hx, h⟩

private lemma sum_subset {C : Set XY} {b t : ℝ} (H : Enclosed C b) : C + tri t ⊆ tri (b + t) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have ha := (tri_mem _ _).mp (H.inside hx)
  have hb := (tri_mem _ _).mp hy
  rw [tri_mem]
  simp only [Prod.fst_add, Prod.snd_add]
  grind

private lemma deficit {C : Set XY} {b t : ℝ} (hc : Convex ℝ C) (hC : IsCompact C)
    (H : Enclosed C b) (ht : 0 ≤ t) :
    volume.real (tri (b + t)) - volume.real (C + tri t) =
      ∑ i, volume.real (pocket C b (b + t) i) := by
  have hs := sum_subset (t := t) H
  have hsum := hC.add (tri_compact t)
  have eqn : tri (b + t) \ (C + tri t) = ⋃ i, pocket C b (b + t) i := by
    ext z
    simp only [mem_sdiff, add_iff (b := b) hc ht, mem_iUnion, pocket, mem_ofPred_eq]
    push Not
    tauto
  rw [← measureReal_sdiff hs hsum.measurableSet (tri_compact _).measure_lt_top.ne, eqn]
  refine measureReal_iUnion_fintype (pockets_disjoint hc H (by linarith)) ?_ ?_
  · exact fun i ↦ (tri_compact (b + t)).measurableSet.inter
      (closed_corner hC _ _ i).measurableSet.compl
  · exact fun i ↦ (measure_mono
      (show pocket C b (b + t) i ⊆ tri (b + t) from fun _ hz ↦ hz.1)).trans_lt
      (tri_compact _).measure_lt_top |>.ne

private lemma coord_shift (b t : ℝ) (z : XY) (i j : Fin 3) :
    coord (b + t) (z + t • vertex i) j = coord b z j + (if j = i then t else 0) := by
  fin_cases i <;> fin_cases j <;> simp [coord, vertex] <;> ring

private lemma fits_shift (C : Set XY) (b t : ℝ) (z : XY) (i : Fin 3) :
    fitsCorner C b (b + t) (z + t • vertex i) i ↔ fitsCorner C b b z i := by
  unfold fitsCorner
  simp_rw [coord_shift]
  constructor <;> rintro ⟨p, hp, h⟩ <;> refine ⟨p, hp, fun j hj ↦ ?_⟩ <;> simpa [hj] using h j hj

private lemma pocket_shift {C : Set XY} {b t : ℝ} (hc : Convex ℝ C) (H : Enclosed C b)
    (ht : 0 ≤ t) (i : Fin 3) :
    pocket C b (b + t) i = (fun z ↦ z + t • vertex i) '' pocket C b b i := by
  ext z
  constructor
  · intro hz
    let p := z - t • vertex i
    have eqn : p + t • vertex i = z := sub_add_cancel _ _
    obtain ⟨hz₁, hz₂⟩ := hz
    have hr : t ≤ coord (b + t) z i := by
      simpa using room hc H (show z ∈ pocket C b (b + t) i from ⟨hz₁, hz₂⟩)
    refine ⟨p, ⟨fun j ↦ ?_, ?_⟩, eqn⟩
    · have he := coord_shift b t p i j
      rw [eqn] at he
      by_cases e : j = i
      · subst j; simp at he; linarith
      · simpa [he, e] using (show 0 ≤ coord (b + t) z j from hz₁ j)
    · intro h
      apply hz₂
      rw [← eqn]
      exact (fits_shift C b t p i).2 h
  · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
    refine ⟨fun j ↦ ?_, fun h ↦ hn ((fits_shift C b t p i).1 h)⟩
    rw [coord_shift]
    exact add_nonneg (hp j) (by split <;> positivity)

lemma translate_area (s : Set XY) (v : XY) :
    volume.real ((fun x ↦ x + v) '' s) = volume.real s := by
  have he : (fun x ↦ x + v) '' s = (fun x ↦ x + -v) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x + -v, hx, by simp⟩
  rw [he, Measure.real, measure_preimage_add_right]
  rfl

/-- Exact area of the sum in coordinates where the bounding triangle has all three contacts. -/
theorem area_add_enclosed {C : Set XY} {b t : ℝ} (hc : Convex ℝ C) (hC : IsCompact C)
    (H : Enclosed C b) (ht : 0 ≤ t) :
    volume.real (C + tri t) = volume.real C + b * t + t^2 / 2 := by
  obtain ⟨p, hp, -⟩ := H.touches 0
  have hb : 0 ≤ b := by
    have := (tri_mem b p).mp (H.inside hp)
    linarith [this.1, this.2.1, this.2.2]
  have hzero : tri 0 = {0} := by
    ext p
    rw [tri_mem, mem_singleton_iff, Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero]
    grind
  have base := deficit hc hC H (le_refl (0 : ℝ))
  simp only [add_zero, hzero, Set.add_singleton, image_id'] at base
  have gain := deficit hc hC H ht
  have mv (i : Fin 3) : volume.real (pocket C b (b + t) i) = volume.real (pocket C b b i) := by
    rw [pocket_shift hc H ht, translate_area]
  simp_rw [mv] at gain
  rw [area_tri (add_nonneg hb ht)] at gain
  rw [area_tri hb] at base
  nlinarith

end
end VibeMath.TriangleSum

-- From VibeMath/TriangleGauge.lean

/-!
# The mixed-area coefficient of a triangle, including a segment

In a triangle frame the three support values of `C` are its least coordinates and
the maximum of `x+s*y`. The triangle with vertices `(0,0), (s,0), (0,1)`
has twice its mixed area with `C` equal to `top - xmin - s*ymin`.
-/

namespace VibeMath.TriangleSum
noncomputable section
open Set MeasureTheory
open scoped Pointwise

structure Supports (C : Set XY) (s xmin ymin top : ℝ) : Prop where
  bounds : ∀ p ∈ C, xmin ≤ p.1 ∧ ymin ≤ p.2 ∧ p.1 + s * p.2 ≤ top
  left : ∃ p ∈ C, p.1 = xmin
  bottom : ∃ p ∈ C, p.2 = ymin
  roof : ∃ p ∈ C, p.1 + s * p.2 = top

private theorem area_standard {C : Set XY} {x y h t : ℝ} (H : Supports C 1 x y h)
    (hc : Convex ℝ C) (hC : IsCompact C) (ht : 0 ≤ t) :
    volume.real (C + tri t) = volume.real C + (h - x - y) * t + t^2 / 2 := by
  let v : XY := (-x, -y)
  let S := (fun p ↦ p + v) '' C
  have hh : Enclosed S (h - x - y) := by
    constructor
    · rintro _ ⟨p, hp, rfl⟩
      rw [tri_mem]
      have hh := H.bounds p hp
      dsimp [v] at *
      grind
    · intro i
      fin_cases i
      · obtain ⟨p, hp, hi⟩ := H.roof
        exact ⟨p + v, mem_image_of_mem _ hp, by simp [coord, v] at *; linarith⟩
      · obtain ⟨p, hp, hi⟩ := H.left
        exact ⟨p + v, mem_image_of_mem _ hp, by simp [coord, v, hi]⟩
      · obtain ⟨p, hp, hi⟩ := H.bottom
        exact ⟨p + v, mem_image_of_mem _ hp, by simp [coord, v, hi]⟩
  have he : S + tri t = (fun p ↦ p + v) '' (C + tri t) := by
    ext p
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
      exact ⟨a + b, add_mem_add ha hb, by change (a + b) + v = (a + v) + b; abel⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a + v, mem_image_of_mem _ ha, b, hb, by change (a + v) + b = (a + b) + v; abel⟩
  have cs : Convex ℝ S := by simpa only [S, add_comm v] using hc.translate v
  have hv := area_add_enclosed (C := S) cs (hC.image (continuous_id.add continuous_const)) hh ht
  simpa only [he, S, translate_area] using hv

def rightTri (s t : ℝ) : Set XY :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ t ∧ p.1 + s * p.2 ≤ s * t}

lemma rightTri_compact {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : IsCompact (rightTri s t) := by
  apply compact_of_box (a := 0) (b := s * t) (c := 0) (e := t)
  · apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
    apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
    exact (isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const)
  · rintro z ⟨hx, hy, ht, h⟩
    exact ⟨⟨hx, by nlinarith [mul_nonneg hs hy]⟩, ⟨hy, ht⟩⟩

lemma rightTri_convex (s t : ℝ) : Convex ℝ (rightTri s t) := by
  have h₁ := (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have h₂ := (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have h₃ := (convex_Iic t).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  exact h₁.inter (h₂.inter (h₃.inter ((convex_Iic (s * t)).linear_preimage
    (LinearMap.fst ℝ ℝ ℝ + s • LinearMap.snd ℝ ℝ ℝ))))

private def stretch (s : ℝ) : XY →ₗ[ℝ] XY :=
  (LinearMap.fst ℝ ℝ ℝ).prod (s • LinearMap.snd ℝ ℝ ℝ)

private lemma stretch_apply (s : ℝ) (z : XY) : stretch s z = (z.1, s * z.2) := rfl

private lemma stretch_area {C : Set XY} (hc : IsCompact C) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (stretch s '' C) = s * volume.real C := by
  have hcomp := hc.image (stretch s).continuous_of_finiteDimensional
  rw [(section_integral hcomp).2, (section_integral hc).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : sectionAt (stretch s '' C) x = s • sectionAt C x := by
    ext y
    constructor
    · rintro ⟨⟨a, b⟩, ha, e⟩
      change (a, s * b) = (x, y) at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨b, ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(x, b), hb, rfl⟩
  simp only [lengthAt, he, Measure.real, Measure.addHaar_smul_of_nonneg volume hs,
    Module.finrank_self, pow_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs]

private lemma segment_area {C : Set XY} {xmin ymin top t : ℝ} (H : Supports C 0 xmin ymin top)
    (hc : Convex ℝ C) (hC : IsCompact C) (ht : 0 ≤ t) :
    volume.real (C + rightTri 0 t) = volume.real C + (top - xmin) * t := by
  have proj : Prod.fst '' C = Icc xmin top := by
    obtain ⟨a, ha, ha'⟩ := H.left
    obtain ⟨b, hb, hb'⟩ := H.roof
    simp only [zero_mul, add_zero] at hb'
    refine Subset.antisymm ?_ ((hc.isPreconnected.image _ continuous_fst.continuousOn).Icc_subset
      (ha' ▸ mem_image_of_mem _ ha) (hb' ▸ mem_image_of_mem _ hb))
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(H.bounds z hz).1, by simpa using (H.bounds z hz).2.2⟩
  have crossSection (x : ℝ) : sectionAt (C + rightTri 0 t) x = sectionAt C x + Icc 0 t := by
    ext y
    constructor
    · rintro ⟨⟨a, b⟩, hu, ⟨c, d⟩, ⟨hc', hd, hd', hc''⟩, e⟩
      simp only [zero_mul, add_zero] at hc''
      change 0 ≤ c at hc'
      have : c = 0 := by grind
      subst c
      change (a + 0, b + d) = (x, y) at e
      simp only [add_zero, Prod.mk.injEq] at e
      exact ⟨b, e.1 ▸ hu, d, ⟨hd, hd'⟩, e.2⟩
    · rintro ⟨b, hb, d, hd, rfl⟩
      exact ⟨(x, b), hb, (0, d), ⟨le_refl _, hd.1, hd.2, by simp⟩, by simp⟩
  have hb : ∀ z ∈ C, z.1 ∈ Icc xmin top := fun z hz ↦ proj ▸ mem_image_of_mem _ hz
  obtain ⟨a, ha, -⟩ := H.left
  have hr := (hb a ha).1.trans (hb a ha).2
  have hsum := hC.add (rightTri_compact (le_refl 0) t)
  have hproj (z : XY) (hz : z ∈ C + rightTri 0 t) : z.1 ∈ Icc xmin top := by
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    have e : v.1 = 0 := le_antisymm (by simpa using hv.2.2.2) hv.1
    simpa [e] using hb u hu
  rw [section_interval hsum hr hproj, section_interval hC hr hb]
  have addlen (x : ℝ) (hx : x ∈ Icc xmin top) :
      lengthAt (C + rightTri 0 t) x = lengthAt C x + t := by
    have hex : x ∈ Prod.fst '' C := proj.symm ▸ hx
    obtain ⟨⟨_, y⟩, hy, rfl⟩ := hex
    rename_i x
    have hn : (sectionAt C x).Nonempty := ⟨y, hy⟩
    obtain ⟨l, hl⟩ := (compact_section hC x).exists_isLeast hn
    obtain ⟨u, hu⟩ := (compact_section hC x).exists_isGreatest hn
    have hconv : Convex ℝ (sectionAt C x) := by
      intro p hp q hq a b ha hb hab
      have hh := hc (show (x, p) ∈ C from hp) (show (x, q) ∈ C from hq) ha hb hab
      change (a * x + b * x, a * p + b * q) ∈ C at hh
      rwa [← add_mul, hab, one_mul] at hh
    have he : sectionAt C x = Icc l u := Subset.antisymm (fun w hw ↦ ⟨hl.2 hw, hu.2 hw⟩)
      (hconv.isPreconnected.Icc_subset hl.1 hu.1)
    have hlu := hl.2 hu.1
    rw [lengthAt, crossSection, he, Set.Icc_add_Icc hlu ht, lengthAt, he,
      Real.volume_real_Icc_of_le hlu, Real.volume_real_Icc_of_le (by linarith)]
    ring
  calc
    _ = ∫ x in xmin..top, lengthAt C x + t :=
      intervalIntegral.integral_congr (by rwa [uIcc_of_le hr])
    _ = _ := by
      rw [intervalIntegral.integral_add (section_integral hC).1.intervalIntegrable
        intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp [smul_eq_mul]

theorem area_add_right {C : Set XY} {s xmin ymin top t : ℝ} (H : Supports C s xmin ymin top)
    (hc : Convex ℝ C) (hC : IsCompact C) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    volume.real (C + rightTri s t) = volume.real C + (top - xmin - s * ymin) * t + s * t^2 / 2 := by
  rcases hs.eq_or_lt with e | hs'
  · subst s
    simpa using segment_area H hc hC ht
  have hdiv (x : ℝ) : s * (x / s) = x := by field_simp
  have hR : stretch s '' rightTri s t = tri (s * t) := by
    ext z
    rw [tri_mem]
    constructor
    · rintro ⟨p, ⟨hx, hy, hyt, h⟩, rfl⟩
      exact ⟨hx, mul_nonneg hs hy, h⟩
    · rintro ⟨hx, hy, h⟩
      refine ⟨(z.1, z.2 / s), ⟨hx, div_nonneg hy hs, (div_le_iff₀ hs').2 (by nlinarith), ?_⟩, ?_⟩
      · change z.1 + s * (z.2 / s) ≤ s * t
        rwa [hdiv]
      · simp [stretch_apply, hdiv]
  have HC : Supports (stretch s '' C) 1 xmin (s * ymin) top := by
    constructor
    · rintro _ ⟨p, hp, rfl⟩
      have h := H.bounds p hp
      exact ⟨h.1, mul_le_mul_of_nonneg_left h.2.1 hs, by simpa [stretch_apply] using h.2.2⟩
    · obtain ⟨p, hp, e⟩ := H.left
      exact ⟨_, mem_image_of_mem _ hp, e⟩
    · obtain ⟨p, hp, e⟩ := H.bottom
      exact ⟨_, mem_image_of_mem (stretch s) hp, by simp [stretch_apply, e]⟩
    · obtain ⟨p, hp, e⟩ := H.roof
      exact ⟨_, mem_image_of_mem (stretch s) hp, by simpa [stretch_apply] using e⟩
  have he := area_standard HC (hc.linear_image _)
    (hC.image (stretch s).continuous_of_finiteDimensional) (mul_nonneg hs ht)
  rw [← hR, ← Set.image_add, stretch_area (hC.add (rightTri_compact hs t)) hs,
    stretch_area hC hs] at he
  apply (mul_left_cancel₀ hs'.ne')
  linear_combination he

end
end VibeMath.TriangleSum

-- From VibeMath/TriangleGenerator.lean

/-!
# Triangle generators and the three support values in an oblique frame
-/

namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563 TriangleSum
open scoped Pointwise NNReal

abbrev BasisMap := XY ≃L[ℝ] Plane
abbrev Form := Plane →L[ℝ] ℝ

def maximum (f : Form) (P : Body) := sSup (f '' (P : Set Plane))

lemma maximum_spec (f : Form) (P : Body) : IsGreatest (f '' (P : Set Plane)) (maximum f P) := by
  obtain ⟨x, hx⟩ := (P.isCompact.image f.continuous).exists_isGreatest (P.nonempty.image f)
  rwa [maximum, hx.csSup_eq]

lemma le_maximum (f : Form) {P : Body} {x : Plane} (hx : x ∈ P) : f x ≤ maximum f P :=
  (maximum_spec f P).2 (mem_image_of_mem _ hx)

private lemma maximum_eq (f : Form) (P : Body) {a : ℝ}
    (bound : ∀ x ∈ P, f x ≤ a) (hit : ∃ x ∈ P, f x = a) : maximum f P = a :=
  (maximum_spec f P).unique ⟨hit, by rintro _ ⟨x, hx, rfl⟩; exact bound x hx⟩

/-- Support functions are additive on Minkowski sums and homogeneous for nonnegative scales. -/
def support (f : Form) : Body →ₗ[ℝ≥0] ℝ where
  toFun := maximum f
  map_add' P Q := by
    apply maximum_eq
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [map_add]
      exact add_le_add (le_maximum f hx) (le_maximum f hy)
    · obtain ⟨x, hx, ex⟩ := (maximum_spec f P).1
      obtain ⟨y, hy, ey⟩ := (maximum_spec f Q).1
      exact ⟨x + y, add_mem_add hx hy, by rw [map_add, ex, ey]⟩
  map_smul' r P := by
    change maximum f (r • P) = (r : ℝ) * maximum f P
    apply maximum_eq
    · rintro _ ⟨x, hx, rfl⟩
      change f ((r : ℝ) • x) ≤ _
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_maximum f hx) r.property
    · obtain ⟨x, hx, e⟩ := (maximum_spec f P).1
      exact ⟨(r : ℝ) • x, ⟨x, hx, rfl⟩, by rw [map_smul, smul_eq_mul, e]⟩

def xf (B : BasisMap) : Form := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp B.symm.toContinuousLinearMap
def yf (B : BasisMap) : Form := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp B.symm.toContinuousLinearMap
def roof (B : BasisMap) (s : ℝ) : Form := xf B + s • yf B

def xmin (B : BasisMap) (P : Body) := -maximum (-xf B) P
def ymin (B : BasisMap) (P : Body) := -maximum (-yf B) P

def cost (B : BasisMap) (s : ℝ) : Body →ₗ[ℝ≥0] ℝ :=
  support (roof B s) + support (-xf B) + s • support (-yf B)

theorem cost_value (B : BasisMap) (s : ℝ) (P : Body) :
    cost B s P = maximum (roof B s) P - xmin B P - s * ymin B P := by
  change maximum (roof B s) P + maximum (-xf B) P + s * maximum (-yf B) P = _
  unfold xmin ymin
  ring

theorem frame_supports (B : BasisMap) (s : ℝ) (P : Body) :
    Supports (B.symm '' (P : Set Plane)) s (xmin B P) (ymin B P) (maximum (roof B s) P) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, ?_, le_maximum (roof B s) hp⟩
    · exact neg_le.mp (le_maximum (-xf B) hp)
    · exact neg_le.mp (le_maximum (-yf B) hp)
  · obtain ⟨p, hp, he⟩ := (maximum_spec (-xf B) P).1
    exact ⟨_, mem_image_of_mem B.symm hp, by change xf B p = -_; change -xf B p = _ at he; linarith⟩
  · obtain ⟨p, hp, he⟩ := (maximum_spec (-yf B) P).1
    exact ⟨_, mem_image_of_mem B.symm hp, by change yf B p = -_; change -yf B p = _ at he; linarith⟩
  · obtain ⟨p, hp, he⟩ := (maximum_spec (roof B s) P).1
    exact ⟨_, mem_image_of_mem B.symm hp, he⟩

def factor (B : BasisMap) := jac (B (1, 0)) (B (0, 1))

theorem basis_frame (B : BasisMap) (o : Plane) (z : XY) :
    B z + o = frame o (B (1, 0)) (B (0, 1)) z := by
  have he : z = z.1 • ((1, 0) : XY) + z.2 • ((0, 1) : XY) := by ext <;> simp
  calc
    B z + o = B (z.1 • ((1, 0) : XY) + z.2 • ((0, 1) : XY)) + o :=
      congrArg (fun w ↦ B w + o) he
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

theorem basis_area (B : BasisMap) (o : Plane) (C : Set XY) :
    volume.real ((fun z ↦ B z + o) '' C) = factor B * volume.real C := by
  simp_rw [basis_frame]
  exact frame_area _ _ _ _

theorem area_right (s : ℝ) (hs : 0 ≤ s) : volume.real (rightTri s 1) = s / 2 := by
  have H : Supports ({0}:Set XY) s 0 0 0 := by
    constructor <;> simp
  have h := area_add_right H (convex_singleton (0 : XY)) isCompact_singleton hs zero_le_one
  have he : ({0}:Set XY) + rightTri s 1 = rightTri s 1 := by simp
  simpa [he, Measure.real] using h

theorem right_scale (s : ℝ) (hs : 0 ≤ s) (t : ℝ≥0) :
    (t : ℝ) • rightTri s 1 = rightTri s t := by
  obtain ⟨t, ht0⟩ := t
  change t • rightTri s 1 = rightTri s t
  ext z
  constructor
  · rintro ⟨z, ⟨hx, hy, hy', hm⟩, rfl⟩
    change 0 ≤ (t : ℝ) * z.1 ∧ 0 ≤ (t : ℝ) * z.2 ∧ _ ∧ _
    refine ⟨mul_nonneg ht0 hx, mul_nonneg ht0 hy, ?_, ?_⟩
    · simpa using mul_le_mul_of_nonneg_left hy' ht0
    · change (t : ℝ) * z.1 + s * ((t : ℝ) * z.2) ≤ _
      calc
        _ = (t : ℝ) * (z.1 + s * z.2) := by ring
        _ ≤ (t : ℝ) * (s * 1) := mul_le_mul_of_nonneg_left hm ht0
        _ = _ := by ring
  · rintro ⟨hx, hy, hy', hm⟩
    rcases ht0.eq_or_lt with ht | ht
    · have hy0 : z.2 = 0 := le_antisymm (hy'.trans_eq ht.symm) hy
      have hx0 : z.1 = 0 := le_antisymm (by simpa [hy0, ← ht] using hm) hx
      have hz : z = 0 := Prod.ext hx0 hy0
      refine ⟨0, ⟨by simp, by simp, by simp, by simpa using hs⟩, ?_⟩
      simp [hz]
    · refine ⟨(z.1 / (t : ℝ), z.2 / (t : ℝ)), ⟨div_nonneg hx ht.le, div_nonneg hy ht.le,
        (div_le_one ht).2 hy', ?_⟩, ?_⟩
      · change z.1 / (t : ℝ) + s * (z.2 / (t : ℝ)) ≤ s * 1
        rw [← mul_div_assoc, ← add_div, mul_one]
        exact (div_le_iff₀ ht).2 hm
      · ext <;> simp [smul_eq_mul] <;> field_simp [ht.ne']

def triangleBody (B : BasisMap) (o : Plane) (s : ℝ≥0) : Body where
  carrier := (fun z ↦ B z + o) '' rightTri s 1
  convex' := by
    simp_rw [basis_frame]
    exact frame_convex _ _ _ (rightTri_convex _ _)
  isCompact' := (rightTri_compact s.property _).image (B.continuous.add continuous_const)
  nonempty' := ⟨B 0 + o, 0, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩

theorem triangle_area (B : BasisMap) (o : Plane) (s : ℝ≥0) :
    area (triangleBody B o s) = factor B * ((s : ℝ) / 2) := by
  change volume.real ((fun z ↦ B z + o) '' rightTri s 1) = _
  exact (basis_area _ _ _).trans (congrArg (factor B * ·) (area_right (s : ℝ) s.property))

def triangleGenerator (B : BasisMap) (o : Plane) (s : ℝ≥0) : Generator where
  shape := triangleBody B o s
  coeff := factor B • cost B s
  expand P t := by
    let C := B.symm '' (P : Set Plane)
    have he : (↑(P + t • triangleBody B o s) : Set Plane) =
        (fun z ↦ B z + (t : ℝ) • o) '' (C + rightTri s t) := by
      change (P : Set Plane) + (t : ℝ) • ((fun z ↦ B z + o) '' rightTri s 1) = _
      erw [← right_scale (s : ℝ) s.property t]
      ext z
      constructor
      · rintro ⟨p, hp, _, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
        exact ⟨B.symm p + (t : ℝ) • q, add_mem_add (mem_image_of_mem _ hp) ⟨q, hq, rfl⟩,
          by simp [map_smul, smul_add, add_assoc]⟩
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
        refine ⟨p, hp, (t : ℝ) • (B q + o), ⟨_, ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
        simp [map_smul, smul_add, add_assoc]
    have hC : volume.real (P : Set Plane) = factor B * volume.real C := by
      have hh := basis_area B 0 C
      simpa [C, image_image] using hh
    have h := area_add_right (frame_supports B s P)
      (P.convex.linear_image B.symm.toLinearEquiv.toLinearMap)
      (P.isCompact.image B.symm.continuous) s.property t.property
    change volume.real (C + rightTri (s : ℝ) (t : ℝ)) = volume.real C + _ + _ at h
    erw [area, he, basis_area, h, triangle_area, LinearMap.smul_apply, smul_eq_mul,
      cost_value, area, hC]
    ring_nf
    rfl

end
end VibeMath.MixedArea

-- From VibeMath/Directions.lean

/-!
# Anchoring the two pieces for fixed directions

The coordinate triangles use opposite endpoints of the same edge as origins.
The unit triangle and its coordinates are valid also when the separator is
parallel to an edge. Translations of the two copies are independent.
-/

namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563 TriangleSum
open scoped NNReal Pointwise

structure Directions (T : Triangle) where
  origin : Plane
  basis : BasisMap
  orthogonalPart : Plane ≃ₗᵢ[ℝ] Plane
  s : ℝ≥0
  s_le : s ≤ 1
  triangle : T.closedInterior = (triangleBody basis origin 1 : Set Plane)

def flip : XY ≃L[ℝ] XY := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun z ↦ (-z.1 - z.2, z.2)
    invFun := fun z ↦ (-z.1 - z.2, z.2)
    left_inv := by rintro ⟨x, y⟩; simp
    right_inv := by rintro ⟨x, y⟩; simp
    map_add' := by rintro ⟨x, y⟩ ⟨u, v⟩; ext <;> simp; ring
    map_smul' := by rintro a ⟨x, y⟩; ext <;> simp; ring }

namespace Directions
variable {T : Triangle} (D : Directions T)

/-- The inverse orthogonal map is applied before forming the second body's Minkowski sums. -/
def secondBasis : BasisMap :=
  (flip.trans D.basis).trans D.orthogonalPart.symm.toContinuousLinearEquiv
def endpoint := D.basis (1, 0) + D.origin
def secondOrigin := D.orthogonalPart.symm D.endpoint
def other : ℝ≥0 := ⟨1 - (D.s : ℝ), sub_nonneg.mpr (by exact_mod_cast D.s_le)⟩

def height (s : ℝ) (z : XY) := z.1 + s * z.2
def level (x : Plane) := roof D.basis D.s (x - D.origin)

def swapCoord (z : XY) : XY := (1 - z.1 - z.2, z.2)

lemma swap_twice (z : XY) : swapCoord (swapCoord z) = z := by ext <;> simp [swapCoord]; ring

lemma swap_inside (z : XY) : swapCoord z ∈ rightTri 1 1 ↔ z ∈ rightTri 1 1 := by
  simp [rightTri, swapCoord]
  grind

lemma first_inside (z : XY) : D.basis z + D.origin ∈ T.closedInterior ↔ z ∈ rightTri 1 1 := by
  rw [D.triangle]
  change _ ∈ (fun z ↦ D.basis z + D.origin) '' rightTri 1 1 ↔ _
  constructor
  · rintro ⟨w, hw, ew⟩
    exact D.basis.injective (add_right_cancel ew) ▸ hw
  · exact fun hz ↦ ⟨z, hz, rfl⟩

lemma second_world (z : XY) : D.orthogonalPart (D.secondBasis z + D.secondOrigin) =
    D.basis (swapCoord z) + D.origin := by
  have he : flip z + (1, 0) = swapCoord z := by
    ext <;> simp [flip, swapCoord]; ring
  calc
    _ = D.basis (flip z) + (D.basis (1, 0) + D.origin) := by
      simp [secondBasis, secondOrigin, endpoint]
    _ = _ := by rw [← add_assoc, ← map_add, he]

lemma second_inside (z : XY) :
    D.orthogonalPart (D.secondBasis z + D.secondOrigin) ∈ T.closedInterior ↔
    z ∈ rightTri 1 1 := by rw [D.second_world, D.first_inside, swap_inside]

lemma first_level (z : XY) : D.level (D.basis z + D.origin) = height D.s z := by
  unfold level
  rw [add_sub_cancel_right]
  change height D.s (D.basis.symm (D.basis z)) = _
  rw [D.basis.symm_apply_apply]

lemma second_level (z : XY) :
    D.level (D.orthogonalPart (D.secondBasis z + D.secondOrigin)) = 1 - height D.other z := by
  rw [D.second_world, D.first_level]
  change (1 - z.1 - z.2) + (D.s : ℝ) * z.2 = 1 - (z.1 + (1 - (D.s : ℝ)) * z.2)
  ring

lemma second_triangle :
    D.orthogonalPart '' (triangleBody D.secondBasis D.secondOrigin 1 : Set Plane)
    = T.closedInterior := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (D.second_inside z).2 hz
  · intro hx
    let z := D.secondBasis.symm (D.orthogonalPart.symm x - D.secondOrigin)
    have ez : D.secondBasis z + D.secondOrigin = D.orthogonalPart.symm x := by simp [z]
    refine ⟨D.orthogonalPart.symm x, ⟨z, ?_, ez⟩, D.orthogonalPart.apply_symm_apply x⟩
    apply (D.second_inside z).1
    simpa [ez] using hx

def A (_ : Directions T) := volume.real T.closedInterior
theorem A_pos : 0 < D.A := triangle_area_pos T

theorem factors : factor D.basis = 2 * D.A ∧ factor D.secondBasis = 2 * D.A := by
  have h₁ : area (triangleBody D.basis D.origin 1) = D.A := congrArg volume.real D.triangle.symm
  have h₂ : area (triangleBody D.secondBasis D.secondOrigin 1) = D.A := by
    have h := motion_area D.orthogonalPart.toIsometryEquiv
      (triangleBody D.secondBasis D.secondOrigin 1 : Set Plane)
    change volume.real (D.orthogonalPart '' _) = _ at h
    rwa [D.second_triangle, eq_comm] at h
  rw [triangle_area] at h₁ h₂
  norm_num at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- The three polygons are the triangle, its image under the inverse map, and the sum of the two
auxiliary triangles cut through the third vertex. -/
def generators : Fin 3 → Generator := ![
  triangleGenerator D.basis D.origin 1,
  triangleGenerator D.secondBasis D.secondOrigin 1,
  joined (triangleGenerator D.basis D.origin D.s)
    (triangleGenerator D.secondBasis D.secondOrigin D.other)]

theorem costs (P : Body) :
    (∀ i, (D.generators i).coeff P ≤ 2 * D.A) ↔
      cost D.basis 1 P ≤ 1 ∧ cost D.secondBasis 1 P ≤ 1 ∧
      cost D.basis D.s P + cost D.secondBasis D.other P ≤ 1 := by
  have ha : 0 < 2 * D.A := by have := D.A_pos; positivity
  have eqn {a : ℝ} : 2 * D.A * a ≤ 2 * D.A ↔ a ≤ 1 := by
    simpa using (mul_le_mul_iff_right₀ ha (b := a) (c := 1))
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  change (factor D.basis * cost D.basis 1 P ≤ _ ∧
    factor D.secondBasis * cost D.secondBasis 1 P ≤ _ ∧
    factor D.basis * cost D.basis D.s P +
    factor D.secondBasis * cost D.secondBasis D.other P ≤ _) ↔ _
  rw [D.factors.1, D.factors.2, ← mul_add, eqn, eqn, eqn]

end Directions

open Directions

/-- Translate a piece in triangle coordinates and impose a support bound on its separator height. -/
def placed (B : BasisMap) (s : ℝ) (P : Body) (u : XY) (k : ℝ) :=
  ∀ p ∈ P, B.symm p + u ∈ rightTri 1 1 ∧ height s (B.symm p + u) ≤ k

def anchor (B : BasisMap) (P : Body) : XY := (-xmin B P, -ymin B P)

theorem anchor_placed (B : BasisMap) (s : ℝ) (P : Body) (h : cost B 1 P ≤ 1) :
    placed B s P (anchor B P) (cost B s P) := by
  intro p hp
  have h₁ := (frame_supports B 1 P).bounds _ (mem_image_of_mem B.symm hp)
  have h₂ := (frame_supports B s P).bounds _ (mem_image_of_mem B.symm hp)
  rw [cost_value] at h ⊢
  change (0 ≤ (B.symm p).1 + -xmin B P ∧ 0 ≤ (B.symm p).2 + -ymin B P ∧
    (B.symm p).2 + -ymin B P ≤ 1 ∧
    (B.symm p).1 + -xmin B P + 1 * ((B.symm p).2 + -ymin B P) ≤ 1 * 1) ∧
    ((B.symm p).1 + -xmin B P) + s * ((B.symm p).2 + -ymin B P) ≤ _
  obtain ⟨hx, hy, hr⟩ := h₁
  constructor
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · linarith [h₂.2.2]

private theorem cost_le {B : BasisMap} {s : ℝ} (hs : 0 ≤ s) {P : Body} {u : XY} {k : ℝ}
    (h : ∀ p ∈ P, 0 ≤ (B.symm p + u).1 ∧ 0 ≤ (B.symm p + u).2 ∧ height s (B.symm p + u) ≤ k) :
    cost B s P ≤ k := by
  obtain ⟨_, ⟨p, hp, rfl⟩, ex⟩ := (frame_supports B s P).left
  obtain ⟨_, ⟨q, hq, rfl⟩, ey⟩ := (frame_supports B s P).bottom
  obtain ⟨_, ⟨r, hr, rfl⟩, ez⟩ := (frame_supports B s P).roof
  have hx := (h p hp).1
  have hy := (h q hq).2.1
  have hz := (h r hr).2.2
  simp only [height, Prod.fst_add, Prod.snd_add] at hx hy hz
  rw [ex] at hx
  rw [ey] at hy
  rw [cost_value]
  nlinarith only [hx, mul_nonneg hs hy, hz, ez]

theorem placed_costs {B : BasisMap} {s : ℝ} (hs : 0 ≤ s) {P : Body} {u : XY} {k : ℝ}
    (h : placed B s P u k) : cost B 1 P ≤ 1 ∧ cost B s P ≤ k := by
  constructor
  · apply cost_le (u := u) zero_le_one
    intro p hp
    obtain ⟨hx, hy, _, hh⟩ := (h p hp).1
    exact ⟨hx, hy, by simpa [height] using hh⟩
  · apply cost_le (u := u) hs
    intro p hp
    obtain ⟨hm, hk⟩ := h p hp
    exact ⟨hm.1, hm.2.1, hk⟩

end
end VibeMath.MixedArea

-- From VibeMath/Anchoring.lean

/-!
# Placing the optimal body for two prescribed directions

The weight maximum determines the scale. The two coordinate minima determine the translations.
The resulting isometry sends the first anchored body to the second one, with the prescribed
orthogonal part. The value theorem compares it with all bodies fitting those directions.
-/

namespace VibeMath.MixedArea
noncomputable section
open MeasureTheory Set OMA.S_mo_352563
open scoped NNReal Pointwise

/-- A translate of the input body in a given frame, using coordinate offset `u`. -/
def shift (B : BasisMap) (o : Plane) (u : XY) : Plane ≃ᵢ Plane :=
  IsometryEquiv.addRight (B u + o)

theorem shift_apply (B : BasisMap) (o : Plane) (u : XY) (p : Plane) :
    shift B o u p = B (B.symm p + u) + o := by
  simp [shift, add_assoc]

/-- After anchoring, the translated body meets each incident side. -/
theorem anchor_contacts (B : BasisMap) (P : Body) :
    (∃ x ∈ P, (B.symm x + anchor B P).1 = 0) ∧
    (∃ y ∈ P, (B.symm y + anchor B P).2 = 0) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, ex⟩ := (frame_supports B 1 P).left
  obtain ⟨_, ⟨y, hy, rfl⟩, ey⟩ := (frame_supports B 1 P).bottom
  exact ⟨⟨x, hx, by simp [anchor, ex]⟩, ⟨y, hy, by simp [anchor, ey]⟩⟩

namespace Directions
variable {T : Triangle} (D : Directions T)

/-- Feasibility means each body can be translated independently into its required wedge,
with the complementary separator heights `k` and `1-k`. -/
def Fits (P : Body) : Prop :=
  ∃ (u v : XY) (k : ℝ), placed D.basis D.s P u k ∧ placed D.secondBasis D.other P v (1 - k)

def Feasible (P : Body) : Prop := ∀ i, (D.generators i).coeff P ≤ 2 * D.A

theorem fits_iff (P : Body) : D.Fits P ↔ D.Feasible P := by
  rw [Feasible, D.costs]
  constructor
  · rintro ⟨u, v, k, h₁, h₂⟩
    obtain ⟨ha, hc⟩ := placed_costs D.s.property h₁
    obtain ⟨hb, hd⟩ := placed_costs D.other.property h₂
    exact ⟨ha, hb, (add_le_add hc hd).trans (by linarith)⟩
  · rintro ⟨ha, hb, h⟩
    refine ⟨_, anchor D.secondBasis P, _, anchor_placed _ _ _ ha, ?_⟩
    intro p hp
    obtain ⟨hi, he⟩ := anchor_placed D.secondBasis D.other P hb p hp
    exact ⟨hi, by linarith⟩

def first (P : Body) := shift D.basis D.origin (anchor D.basis P)

def second (P : Body) :=
  (shift D.secondBasis D.secondOrigin (anchor D.secondBasis P)).trans
    D.orthogonalPart.toIsometryEquiv

def transport (P : Body) := (D.first P).symm.trans (D.second P)

theorem transport_first (P : Body) (p : Plane) : D.transport P (D.first P p) = D.second P p := by
  simp [transport]

theorem transport_image (P : Body) :
    D.transport P '' (D.first P '' (P : Set Plane)) = D.second P '' (P : Set Plane) := by
  rw [image_image]
  simp only [transport_first]

/-- The linear part of the actual isometry is the selected orthogonal map. -/
theorem transport_sub (P : Body) (x y : Plane) :
    D.transport P x - D.transport P y = D.orthogonalPart (x - y) := by
  simp only [transport, first, second, shift, IsometryEquiv.trans_apply,
    IsometryEquiv.addRight_symm, IsometryEquiv.addRight_apply,
    LinearIsometryEquiv.coe_toIsometryEquiv]
  rw [← map_sub]
  congr 1
  abel

theorem anchored_bounds (P : Body) (h : D.Feasible P) {p : Plane} (hp : p ∈ P) :
    D.first P p ∈ T.closedInterior ∧ D.second P p ∈ T.closedInterior ∧
    D.level (D.first P p) ≤ cost D.basis D.s P ∧ cost D.basis D.s P ≤ D.level (D.second P p) := by
  obtain ⟨ha, hb, hsum⟩ := (D.costs P).mp h
  obtain ⟨hin, hlo⟩ := anchor_placed D.basis D.s P ha p hp
  obtain ⟨him, hhi⟩ := anchor_placed D.secondBasis D.other P hb p hp
  change shift _ _ _ _ ∈ _ ∧ D.orthogonalPart (shift _ _ _ _) ∈ _ ∧
    D.level (shift _ _ _ _) ≤ _ ∧ _ ≤ D.level (D.orthogonalPart (shift _ _ _ _))
  rw [shift_apply, shift_apply, D.first_inside, D.second_inside, D.first_level, D.second_level]
  exact ⟨hin, him, hlo, by linarith⟩

theorem level_surjective : Function.Surjective (roof D.basis D.s) := by
  intro r
  refine ⟨D.basis (r, 0), ?_⟩
  change height D.s (D.basis.symm (D.basis (r, 0))) = _
  simp [height]

theorem anchored_separated (P : Body) (h : D.Feasible P) :
    Disjoint (interior (D.first P '' (P : Set Plane)))
      (interior (D.second P '' (P : Set Plane))) := by
  let f := roof D.basis D.s
  let k := cost D.basis D.s P + f D.origin
  have low : D.first P '' (P : Set Plane) ⊆ f ⁻¹' Iic k := by
    rintro _ ⟨p, hp, rfl⟩
    have hl : f (D.first P p - D.origin) ≤ cost D.basis D.s P :=
      (D.anchored_bounds P h hp).2.2.1
    rw [map_sub] at hl
    exact sub_le_iff_le_add.mp hl
  have high : D.second P '' (P : Set Plane) ⊆ f ⁻¹' Ici k := by
    rintro _ ⟨p, hp, rfl⟩
    have hh : cost D.basis D.s P ≤ f (D.second P p - D.origin) :=
      (D.anchored_bounds P h hp).2.2.2
    rw [map_sub] at hh
    exact le_sub_iff_add_le.mp hh
  have hl := interior_mono low
  have hh := interior_mono high
  rw [f.interior_preimage D.level_surjective, interior_Iic] at hl
  rw [f.interior_preimage D.level_surjective, interior_Ici] at hh
  rw [disjoint_left]
  exact fun x hx hy ↦ (show f x < k from hl hx).asymm (show k < f x from hh hy)

/-- Translate the first piece to the low vertex and the orthogonal copy to the high vertex. -/
def arrange (P : Body) (hp : 0 < area P) (h : D.Feasible P) : Packing T where
  piece := D.first P '' (P : Set Plane)
  motion := D.transport P
  compact_piece := P.isCompact.image (D.first P).continuous
  convex_piece := P.convex.affine_image
    (D.first P).toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap
  hasInterior := by
    rw [show D.first P '' (P : Set Plane) = (D.first P).toHomeomorph '' P by rfl,
      ← (D.first P).toHomeomorph.image_interior]
    exact (convex_interior_nonempty P.convex hp).image _
  first_inside := by
    rintro _ ⟨p, hmem, rfl⟩
    exact (D.anchored_bounds P h hmem).1
  second_inside := by
    rw [D.transport_image]
    rintro _ ⟨p, hmem, rfl⟩
    exact (D.anchored_bounds P h hmem).2.1
  separate := by rw [D.transport_image]; exact D.anchored_separated P h

theorem coverage_arrange (P : Body) (hp : 0 < area P) (h : D.Feasible P) :
    coverage (D.arrange P hp h) = 2 * area P / D.A := by
  rw [coverage_eq]
  change 2 * volume.real (D.first P '' (P : Set Plane)) / D.A = _
  rw [motion_area]
  rfl

/-- The weight problem maximizes area, with the directions held fixed. -/
def Maximizes (w : Fin 3 → ℝ≥0) : Prop :=
  w ∈ Weights ∧ ∀ v ∈ Weights, area (blend D.generators v).shape ≤ area (blend D.generators w).shape

def weights := Faces.bestWeights D.generators

theorem weights_max : D.Maximizes D.weights :=
  Faces.bestWeights_max D.generators

def W (w : Fin 3 → ℝ≥0) := (blend D.generators w).shape

theorem W_pos {w : Fin 3 → ℝ≥0} (h : D.Maximizes w) : 0 < area (D.W w) := by
  have hm := h.2 _ (weight_vertex 0)
  rw [vertex_shape] at hm
  have he : area (D.generators 0).shape = D.A := congrArg volume.real D.triangle.symm
  exact D.A_pos.trans_le (he.symm.trans_le hm)

/-- The scale factor in the manuscript is the ratio of the two areas. -/
def scale (w : Fin 3 → ℝ≥0) : ℝ≥0 :=
  ⟨D.A / area (D.W w), div_nonneg D.A_pos.le (area_nonneg _)⟩

def candidate (w : Fin 3 → ℝ≥0) := D.scale w • D.W w

theorem candidate_spec {w : Fin 3 → ℝ≥0} (h : D.Maximizes w) :
    D.Feasible (D.candidate w) ∧ area (D.candidate w) = D.A ^ 2 / area (D.W w) ∧
      ∀ P : Body, D.Fits P → area P ≤ area (D.candidate w) := by
  obtain ⟨hf, ha, hu⟩ := weighted_optimal D.generators D.A_pos w h.1 h.2 (D.W_pos h)
  exact ⟨hf, ha, fun P hp ↦ hu P ((D.fits_iff P).mp hp)⟩

theorem candidate_pos {w : Fin 3 → ℝ≥0} (h : D.Maximizes w) : 0 < area (D.candidate w) := by
  rw [(D.candidate_spec h).2.1]
  exact div_pos (pow_pos D.A_pos _) (D.W_pos h)

/-- The packing returned by any maximizing choice of weights. -/
def construct (w : Fin 3 → ℝ≥0) (h : D.Maximizes w) : Packing T :=
  D.arrange (D.candidate w) (D.candidate_pos h) (D.candidate_spec h).1

theorem coverage_construct (w : Fin 3 → ℝ≥0) (h : D.Maximizes w) :
    coverage (D.construct w h) = 2 * D.A / area (D.W w) := by
  rw [construct, coverage_arrange, (D.candidate_spec h).2.1]
  have ha := D.A_pos
  have hw := D.W_pos h
  field_simp

theorem construct_optimal (w : Fin 3 → ℝ≥0) (h : D.Maximizes w)
    (P : Body) (hp : D.Fits P) :
    2 * area P / D.A ≤ coverage (D.construct w h) := by
  rw [construct, coverage_arrange]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((D.candidate_spec h).2.2 P hp) (by norm_num)) D.A_pos.le

end Directions
end
end VibeMath.MixedArea

-- From VibeMath/Vertices.lean

/-!
# Evaluating the matrix at vertices

A triangle generator is the convex hull of three points, with repetitions at a
segment endpoint. Its support is a maximum of three numbers. Thus all entries
of the matrix use only the triangle coordinates, the two direction parameters,
arithmetic and comparisons.
-/

namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563 TriangleSum
open scoped NNReal Pointwise Matrix

def vertices (B : BasisMap) (o : Plane) (s : ℝ) : Fin 3 → Plane :=
  ![o, B (s, 0) + o, B (0, 1) + o]

theorem triangle_hull (B : BasisMap) (o : Plane) (s : ℝ≥0) :
    (triangleBody B o s : Set Plane) = convexHull ℝ (range (vertices B o s)) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hy', h⟩, rfl⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change y ≤ 1 at hy'
    change x + (s : ℝ) * y ≤ (s : ℝ) * 1 at h
    obtain ⟨u, hu, hu', hx'⟩ : ∃ u : ℝ, 0 ≤ u ∧ u + y ≤ 1 ∧ u * (s : ℝ) = x := by
      have h0 : (0 : ℝ) ≤ (s : ℝ) := s.property
      rcases h0.eq_or_lt with hs|hs
      · rw [← hs] at h ⊢
        exact ⟨0, le_rfl, by linarith, by linarith⟩
      · refine ⟨x / s, div_nonneg hx hs.le, ?_, div_mul_cancel₀ _ hs.ne'⟩
        rw [← le_sub_iff_add_le, div_le_iff₀ hs]
        linarith
    let w : Fin 3 → ℝ := ![1 - u - y, u, y]
    have hn : ∀ i ∈ Finset.univ, 0 ≤ w i := by
      intro i _
      fin_cases i <;> simp [w] <;> linarith
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hem := (convex_convexHull ℝ (range (vertices B o s))).sum_mem hn hw
      (fun i _ ↦ subset_convexHull ℝ _
        (show vertices B o s i ∈ range (vertices B o s) from ⟨i, rfl⟩))
    have e : ∑ i, w i • vertices B o s i = B (x, y) + o := by
      have he : u • ((s, 0) : XY) + y • ((0, 1) : XY) = (x, y) := by ext <;> simp [hx']
      rw [Fin.sum_univ_three]
      change (1 - u - y) • o + u • (B (s, 0) + o) + y • (B (0, 1) + o) = _
      rw [← he, map_add, map_smul, map_smul]
      module
    rwa [e] at hem
  · apply convexHull_min _ (triangleBody B o s).convex
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, ⟨by simp, by simp, by simp, by simp⟩, by simp [vertices]⟩
    · exact ⟨(s, 0), ⟨s.property, le_rfl, zero_le_one, by simp⟩, rfl⟩
    · exact ⟨(0, 1), ⟨le_rfl, zero_le_one, le_rfl, by simp⟩, rfl⟩

def vertexMax (f : Form) (v : Fin 3 → Plane) := max (f (v 0)) (max (f (v 1)) (f (v 2)))

theorem support_hull (f : Form) (P : Body) (v : Fin 3 → Plane)
    (h : (P : Set Plane) = convexHull ℝ (range v)) :
    support f P = vertexMax f v := by
  have hv (i : Fin 3) : v i ∈ P := by
    change v i ∈ (P : Set Plane)
    rw [h]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hsub : (P : Set Plane) ⊆ {x | f x ≤ vertexMax f v} := by
    rw [h]
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    rintro _ ⟨i, rfl⟩
    change f (v i) ≤ _
    fin_cases i <;> simp [vertexMax]
  obtain ⟨x, hx, he⟩ := (maximum_spec f P).1
  exact le_antisymm (he.symm.trans_le (hsub hx))
    (max_le (le_maximum _ (hv 0)) (max_le (le_maximum _ (hv 1)) (le_maximum _ (hv 2))))

theorem support_triangle (f : Form) (B : BasisMap) (o : Plane) (s : ℝ≥0) :
    support f (triangleBody B o s) = vertexMax f (vertices B o s) :=
  support_hull _ _ _ (triangle_hull _ _ _)

def vertexCost (B : BasisMap) (s : ℝ) (v : Fin 3 → Plane) :=
  vertexMax (roof B s) v + vertexMax (-xf B) v + s * vertexMax (-yf B) v

theorem cost_triangle (B : BasisMap) (s : ℝ) (E : BasisMap) (o : Plane) (t : ℝ≥0) :
    cost B s (triangleBody E o t) = vertexCost B s (vertices E o t) := by
  change support (roof B s) _ + support (-xf B) _ + s * support (-yf B) _ = _
  rw [support_triangle, support_triangle, support_triangle]
  rfl

theorem cost_cut (B : BasisMap) (o : Plane) {s : ℝ≥0} (hs : s ≤ 1) :
    cost B 1 (triangleBody B o s) = 1 := by
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  rw [cost_triangle]
  simp [vertexCost, vertexMax, vertices, roof, xf, yf]
  grind

/-- The four independent mixed terms correspond to the pairs
`(T,RT)`, `(T,RV)`, `(U,RT)`, and `(U,RV)`. -/
def matrixOf (C a b d e : ℝ) : Gram :=
  !![C, a, C + b; a, C, C + d; C + b, C + d, C + 2 * e]

def fromVertices (B : BasisMap) (C s : ℝ) (rt rv : Fin 3 → Plane) : Gram :=
  matrixOf C (C * vertexCost B 1 rt) (C * vertexCost B 1 rv)
    (C * vertexCost B s rt) (C * vertexCost B s rv)

namespace Directions
variable {T : Triangle} (D : Directions T)

def vertexMatrix : Gram :=
  fromVertices D.basis (2 * D.A) D.s (vertices D.secondBasis D.secondOrigin 1)
    (vertices D.secondBasis D.secondOrigin D.other)

theorem gram_vertex : gram D.generators = D.vertexMatrix := by
  let F := triangleGenerator D.basis D.origin 1
  let R := triangleGenerator D.secondBasis D.secondOrigin 1
  let U := triangleGenerator D.basis D.origin D.s
  let V := triangleGenerator D.secondBasis D.secondOrigin D.other
  let C := 2 * D.A
  have hf (s : ℝ≥0) : 2 * area (triangleGenerator D.basis D.origin s).shape = C * s := by
    change 2 * area (triangleBody D.basis D.origin s) = _
    rw [triangle_area, D.factors.1]
    dsimp [C]
    ring
  have hr (s : ℝ≥0) :
      2 * area (triangleGenerator D.secondBasis D.secondOrigin s).shape = C * s := by
    change 2 * area (triangleBody D.secondBasis D.secondOrigin s) = _
    rw [triangle_area, D.factors.2]
    dsimp [C]
    ring
  have hff : F.coeff F.shape = C := by
    rw [coeff_self, hf]
    simp
  have hrr : R.coeff R.shape = C := by
    rw [coeff_self, hr]
    simp
  have hfu : F.coeff U.shape = C := by
    change factor D.basis * cost D.basis 1 (triangleBody D.basis D.origin D.s) = C
    rw [cost_cut _ _ D.s_le, mul_one, D.factors.1]
  have hrv : R.coeff V.shape = C := by
    have ho : D.other ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      change 1 - (D.s : ℝ) ≤ 1
      exact sub_le_self _ D.s.property
    change factor D.secondBasis *
      cost D.secondBasis 1 (triangleBody D.secondBasis D.secondOrigin D.other) = C
    rw [cost_cut _ _ ho, mul_one, D.factors.2]
  have hfw : F.coeff (joined U V).shape = C + F.coeff V.shape := by
    change F.coeff (U.shape + V.shape) = _
    rw [map_add, hfu]
  have hrw : R.coeff (joined U V).shape = C + U.coeff R.shape := by
    change R.coeff (U.shape + V.shape) = _
    rw [map_add, hrv, coeff_symm R U, add_comm]
  have hww : (joined U V).coeff (joined U V).shape = C + 2 * U.coeff V.shape := by
    rw [coeff_self]
    change 2 * area (U.shape + V.shape) = _
    rw [area_add U.shape V, coeff_symm V U]
    have hu : 2 * area U.shape = C * D.s := hf D.s
    have hv : 2 * area V.shape = C * (1 - (D.s : ℝ)) := hr D.other
    linarith
  have hgram : gram D.generators =
      matrixOf C (F.coeff R.shape) (F.coeff V.shape) (U.coeff R.shape) (U.coeff V.shape) := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hff
    · rfl
    · exact hfw
    · exact coeff_symm R F
    · exact hrr
    · exact hrw
    · exact (coeff_symm (joined U V) F).trans hfw
    · exact (coeff_symm (joined U V) R).trans hrw
    · exact hww
  have hcross (s t : ℝ≥0) :
      (triangleGenerator D.basis D.origin s).coeff
        (triangleGenerator D.secondBasis D.secondOrigin t).shape =
      C * vertexCost D.basis s (vertices D.secondBasis D.secondOrigin t) := by
    change factor D.basis * cost D.basis s (triangleBody D.secondBasis D.secondOrigin t) = _
    rw [D.factors.1, cost_triangle]
  rw [hgram]
  dsimp only [F, R, U, V, vertexMatrix, fromVertices]
  rw [hcross, hcross, hcross, hcross]
  rfl

/-- Finite generators for the polygon before scaling. The set has at most `3^4` points. -/
def sums (w : Fin 3 → ℝ≥0) : Set Plane :=
  (w 0 : ℝ) • range (vertices D.basis D.origin 1) +
  (w 1 : ℝ) • range (vertices D.secondBasis D.secondOrigin 1) +
  (w 2 : ℝ) • (range (vertices D.basis D.origin D.s) +
    range (vertices D.secondBasis D.secondOrigin D.other))

theorem sums_finite (w : Fin 3 → ℝ≥0) : (D.sums w).Finite :=
  (((finite_range _).smul_set).add ((finite_range _).smul_set)).add
    (((finite_range _).add (finite_range _)).smul_set)

theorem W_hull (w : Fin 3 → ℝ≥0) : (D.W w : Set Plane) = convexHull ℝ (D.sums w) := by
  change (w 0 : ℝ) • (triangleBody D.basis D.origin 1 : Set Plane) +
    (w 1 : ℝ) • (triangleBody D.secondBasis D.secondOrigin 1 : Set Plane) +
    (w 2 : ℝ) • ((triangleBody D.basis D.origin D.s : Set Plane) +
      (triangleBody D.secondBasis D.secondOrigin D.other : Set Plane)) = _
  simp only [sums, convexHull_add, convexHull_smul, triangle_hull, NNReal.coe_one]

/-- The actual output pieces are convex hulls of finite point sets. -/
theorem construct_hulls {w : Fin 3 → ℝ≥0} (hw : D.Maximizes w) :
    let p := D.construct w hw
    let S := (D.scale w : ℝ) • D.sums w
    p.piece = convexHull ℝ (D.first (D.candidate w) '' S) ∧
      p.motion '' p.piece = convexHull ℝ (D.second (D.candidate w) '' S) := by
  intro p S
  have he (g : Plane ≃ᵢ Plane) :
      g '' (D.candidate w : Set Plane) = convexHull ℝ (g '' S) := by
    change g '' ((D.scale w : ℝ) • (D.W w : Set Plane)) = _
    rw [D.W_hull, ← convexHull_smul]
    exact g.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap.image_convexHull S
  refine ⟨he _, ?_⟩
  change D.transport _ '' (D.first _ '' (D.candidate w : Set Plane)) = _
  rw [D.transport_image]
  exact he _

end Directions
end
end VibeMath.MixedArea

-- From VibeMath/SeparatorCharts.lean

/-!
# Every packing occurs in one of the three edge charts

Choose the low and high vertices of a separating functional. Swapping the
copies and reversing the functional if necessary lets us take a cyclically
ordered edge. The third vertex fixes a parameter in the entire closed interval
from zero to one.
-/

namespace VibeMath.MixedArea
noncomputable section
open MeasureTheory Set OMA.S_mo_352563 TriangleSum
open scoped NNReal

/-- A labeling of the vertices in which `i` and `j` will be the low and high vertices. -/
structure Edge (T : Triangle) where
  i : Plane
  j : Plane
  k : Plane
  image : T.closedInterior = frame i (j - i) (k - i) '' wedge

def cyclic (T : Triangle) : Fin 3 → Edge T :=
  let a := T.points 0
  let b := T.points 1
  let c := T.points 2
  let hab := triangle_image T
  let hbc := hab.trans (wedge_cycle a b c)
  ![⟨a, b, c, hab⟩, ⟨b, c, a, hbc⟩, ⟨c, a, b, hbc.trans (wedge_cycle b c a)⟩]

namespace Edge
variable {T : Triangle} (e : Edge T)

def axesMap : XY →ₗ[ℝ] Plane where
  toFun z := z.1 • (e.j - e.i) + z.2 • (e.k - e.i)
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' a z := by simp [smul_add, smul_smul]

lemma bijective : Function.Bijective e.axesMap := by
  have he : frame 0 (e.j - e.i) (e.k - e.i) = e.axesMap := by
    funext z
    rw [frame, add_zero]
    rfl
  rw [← he]
  exact frame_bijective 0 (jac_pos_of_image e.image)

def basis : BasisMap := (LinearEquiv.ofBijective e.axesMap e.bijective).toContinuousLinearEquiv

theorem basis_apply (z : XY) : e.basis z = z.1 • (e.j - e.i) + z.2 • (e.k - e.i) := rfl

lemma image_basis : T.closedInterior = (triangleBody e.basis e.i 1 : Set Plane) := by
  have eq : rightTri 1 1 = wedge := by
    ext z
    simp [wedge, rightTri]
    grind
  change T.closedInterior = (fun z ↦ e.basis z + e.i) '' rightTri 1 1
  rw [eq]
  exact e.image

def directions (Q : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ≥0) (hs : s ≤ 1) : Directions T :=
  ⟨e.i, e.basis, Q, s, hs, e.image_basis⟩

def Ordered (f : Form) : Prop := f e.i ≤ f e.k ∧ f e.k ≤ f e.j

theorem width_pos (f : Form) (hf : f ≠ 0) (h : e.Ordered f) : 0 < f e.j - f e.i := by
  have hle := h.1.trans h.2
  refine sub_pos.mpr (lt_of_le_of_ne hle fun he ↦ hf ?_)
  have hj : f (e.j - e.i) = 0 := by rw [map_sub, he, sub_self]
  have hk : f (e.k - e.i) = 0 := by rw [map_sub]; linarith [h.1, h.2]
  ext x
  obtain ⟨z, rfl⟩ := e.basis.surjective x
  simp [basis_apply, map_add, map_smul, hj, hk]

theorem normalized (f : Form) (hf : f ≠ 0) (h : e.Ordered f)
    (Q : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ (s : ℝ≥0) (hs : s ≤ 1), ∀ p : Plane,
      (e.directions Q s hs).level p = (f p - f e.i) / (f e.j - f e.i) := by
  have hw := e.width_pos f hf h
  let s : ℝ≥0 := ⟨(f e.k - f e.i) / (f e.j - f e.i), div_nonneg (sub_nonneg.mpr h.1) hw.le⟩
  have hs : s ≤ 1 := by
    change (f e.k - f e.i) / (f e.j - f e.i) ≤ 1
    exact (div_le_one hw).2 (sub_le_sub h.2 le_rfl)
  refine ⟨s, hs, fun p ↦ ?_⟩
  let D := e.directions Q s hs
  obtain ⟨z, hz⟩ := e.basis.surjective (p - e.i)
  have hp : D.basis z + D.origin = p := by change e.basis z + e.i = p; rw [hz, sub_add_cancel]
  rw [← hp, D.first_level]
  change z.1 + ((f e.k - f e.i) / (f e.j - f e.i)) * z.2 =
    (f (e.basis z + e.i) - f e.i) / (f e.j - f e.i)
  rw [basis_apply, map_add, map_add, map_smul, map_smul, map_sub, map_sub]
  simp only [smul_eq_mul]
  field_simp
  ring

end Edge

variable {T : Triangle}

theorem choose_edge (T : Triangle) (f : Form) :
    ∃ n, (cyclic T n).Ordered f ∨ (cyclic T n).Ordered (-f) := by
  let a := T.points 0
  let b := T.points 1
  let c := T.points 2
  have h₀ : (cyclic T 0).Ordered f ∨ (cyclic T 0).Ordered (-f) ↔
      (f a ≤ f c ∧ f c ≤ f b) ∨ (-f a ≤ -f c ∧ -f c ≤ -f b) := Iff.rfl
  have h₁ : (cyclic T 1).Ordered f ∨ (cyclic T 1).Ordered (-f) ↔
      (f b ≤ f a ∧ f a ≤ f c) ∨ (-f b ≤ -f a ∧ -f a ≤ -f c) := Iff.rfl
  have h₂ : (cyclic T 2).Ordered f ∨ (cyclic T 2).Ordered (-f) ↔
      (f c ≤ f b ∧ f b ≤ f a) ∨ (-f c ≤ -f b ∧ -f b ≤ -f a) := Iff.rfl
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  erw [h₀, h₁, h₂]
  grind

def reverse (p : Packing T) : Packing T where
  piece := p.motion '' p.piece
  motion := p.motion.symm
  compact_piece := p.compact_piece.image p.motion.continuous
  convex_piece := mate_convex p
  hasInterior := mate_interior p
  first_inside := p.second_inside
  second_inside := by simpa [image_image] using p.first_inside
  separate := by simpa [image_image] using p.separate.symm

theorem coverage_reverse (p : Packing T) : coverage (reverse p) = coverage p := by
  rw [coverage_eq, coverage_eq]
  change 2 * volume.real (p.motion '' p.piece) / _ = _
  rw [motion_area]

def ofPacking (p : Packing T) : Body :=
  ⟨p.piece, p.convex_piece, p.compact_piece, p.hasInterior.mono interior_subset⟩

theorem ofPacking_area (p : Packing T) :
    2 * area (ofPacking p) / volume.real T.closedInterior = coverage p := (coverage_eq p).symm

namespace Directions

/-- A packing with the specified orthogonal part and separator direction.
The translation and the position of the separating line remain free. -/
def Prescribed (D : Directions T) (p : Packing T) : Prop :=
  (∀ x y, D.orthogonalPart (x - y) = p.motion x - p.motion y) ∧
    ∃ k, ∀ x ∈ p.piece, D.level x ≤ k ∧ k ≤ D.level (p.motion x)

variable (D : Directions T)

theorem fits_of_prescribed (p : Packing T) (hp : D.Prescribed p) : D.Fits (ofPacking p) := by
  obtain ⟨hQ, k, hk⟩ := hp
  let u := D.basis.symm (-D.origin)
  let v := D.secondBasis.symm (D.orthogonalPart.symm (p.motion 0) - D.secondOrigin)
  have hu (x : Plane) : D.basis (D.basis.symm x + u) + D.origin = x := by simp [u]
  have hv (x : Plane) :
      D.orthogonalPart (D.secondBasis (D.secondBasis.symm x + v) + D.secondOrigin) =
      p.motion x := by
    have hlin := hQ x 0
    rw [sub_zero] at hlin
    simp only [v, map_add, ContinuousLinearEquiv.apply_symm_apply, add_assoc, sub_add_cancel,
      LinearIsometryEquiv.apply_symm_apply, hlin]
  refine ⟨u, v, k, ?_, ?_⟩
  · intro x hx
    constructor
    · apply (D.first_inside _).1
      rw [hu]
      exact p.first_inside hx
    · rw [← D.first_level, hu]
      exact (hk x hx).1
  · intro x hx
    constructor
    · apply (D.second_inside _).1
      rw [hv]
      exact p.second_inside (mem_image_of_mem _ hx)
    · have hlow := (hk x hx).2
      rw [← hv x, D.second_level] at hlow
      exact le_sub_comm.mp hlow

end Directions

/-- For this orientation and normalized separator the given packing meets all three constraints. -/
theorem capture (p : Packing T) (e : Edge T) (f : Form) (b : ℝ)
    (hf : f ≠ 0) (ho : e.Ordered f)
    (hl : ∀ x ∈ p.piece, f x ≤ b) (hh : ∀ x ∈ p.piece, b ≤ f (p.motion x)) :
    ∃ (Q : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ≥0) (hs : s ≤ 1),
      (e.directions Q s hs).Fits (ofPacking p) := by
  let Q := p.motion.toRealAffineIsometryEquiv.linearIsometryEquiv
  obtain ⟨s, hs, hlevel⟩ := e.normalized f hf ho Q
  let D := e.directions Q s hs
  have hw := e.width_pos f hf ho
  refine ⟨Q, s, hs, D.fits_of_prescribed p ⟨?_, (b - f e.i) / (f e.j - f e.i), ?_⟩⟩
  · intro x y
    exact p.motion.toRealAffineIsometryEquiv.map_vsub x y
  · intro x hx
    rw [hlevel, hlevel]
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub (hl x hx) le_rfl) hw.le,
      div_le_div_of_nonneg_right (sub_le_sub (hh x hx) le_rfl) hw.le⟩

/-- Reversing the ordered pair allows the same three cyclic edges for every triangle. -/
theorem all_packings (p : Packing T) :
    ∃ (n : Fin 3) (Q : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ≥0) (hs : s ≤ 1) (P : Body),
      ((cyclic T n).directions Q s hs).Fits P ∧
      2 * area P / volume.real T.closedInterior = coverage p := by
  obtain ⟨f, b, hf, hlo, hhi⟩ := packing_separator p
  obtain ⟨n, hn | hn⟩ := choose_edge T f
  · obtain ⟨Q, s, hs, h⟩ := capture p (cyclic T n) f b hf hn hlo hhi
    exact ⟨n, Q, s, hs, _, h, ofPacking_area p⟩
  · have hl : ∀ x ∈ (reverse p).piece, (-f) x ≤ -b := by
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (hhi x hx)
    have hh : ∀ x ∈ (reverse p).piece, -b ≤ (-f) ((reverse p).motion x) := by
      rintro _ ⟨x, hx, rfl⟩
      change -b ≤ -f (p.motion.symm (p.motion x))
      rw [p.motion.symm_apply_apply]
      exact neg_le_neg (hlo x hx)
    obtain ⟨Q, s, hs, h⟩ := capture (reverse p) (cyclic T n) (-f) (-b) (neg_ne_zero.mpr hf) hn hl hh
    exact ⟨n, Q, s, hs, _, h, (ofPacking_area _).trans (coverage_reverse p)⟩

end
end VibeMath.MixedArea

-- From VibeMath/OrthogonalCharts.lean

/-!
# Rational charts for the orthogonal group

The columns are `(a,c)` and `δ(-c,a)`, where `(a,c) = σ(1-q²,2q)/(1+q²)`.
The sign `σ` selects the semicircle and `δ` the orientation. Both endpoints of the
parameter interval are allowed.
-/

namespace VibeMath.MixedArea
noncomputable section
open Set OMA.S_mo_352563
open scoped NNReal

def sign (positive : Bool) : ℝ := if positive then 1 else -1

@[simp] theorem sign_sq (positive : Bool) : sign positive ^ 2 = 1 := by
  cases positive <;> norm_num [sign]

def chartX (σ : Bool) (q : ℝ) := sign σ * ((1 - q ^ 2) / (1 + q ^ 2))
def chartY (σ : Bool) (q : ℝ) := sign σ * ((2 * q) / (1 + q ^ 2))

theorem chart_unit (σ : Bool) (q : ℝ) : chartX σ q ^ 2 + chartY σ q ^ 2 = 1 := by
  rw [chartX, chartY, mul_pow, mul_pow, sign_sq]
  have hd : 0 < 1 + q ^ 2 := by positivity
  field_simp
  ring

private theorem semicircle {x y : ℝ} (hu : x ^ 2 + y ^ 2 = 1) (hx : 0 ≤ x) :
    ∃ q ∈ Icc (-1 : ℝ) 1, (1 - q ^ 2) / (1 + q ^ 2) = x ∧ (2 * q) / (1 + q ^ 2) = y := by
  let q := y / (1 + x)
  have hp : 0 < 1 + x := by linarith
  have hq : q * (1 + x) = y := div_mul_cancel₀ _ hp.ne'
  have hq' : q * y = 1 - x := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination y * hq + hu
  have hden : 0 < 1 + q ^ 2 := by positivity
  refine ⟨q, ⟨(le_div_iff₀ hp).2 ?_, (div_le_iff₀ hp).2 ?_⟩,
    (div_eq_iff hden.ne').2 ?_, (div_eq_iff hden.ne').2 ?_⟩
  · nlinarith [sq_nonneg (1 + y), sq_nonneg x]
  · nlinarith [sq_nonneg (1 - y), sq_nonneg x]
  · linear_combination -q * hq - hq'
  · linear_combination hq - q * hq'

theorem circle_charts {a c : ℝ} (hu : a ^ 2 + c ^ 2 = 1) :
    ∃ (σ : Bool) (q : Icc (-1 : ℝ) 1), chartX σ q = a ∧ chartY σ q = c := by
  rcases le_total 0 a with ha|ha
  · obtain ⟨q, hq, hx, hy⟩ := semicircle hu ha
    exact ⟨true, ⟨q, hq⟩, by simpa [chartX, sign] using hx, by simpa [chartY, sign] using hy⟩
  · obtain ⟨q, hq, hx, hy⟩ := semicircle (x := -a) (y := -c) (by simpa using hu) (neg_nonneg.mpr ha)
    refine ⟨false, ⟨q, hq⟩, ?_, ?_⟩
    · change sign false * ((1 - q ^ 2) / (1 + q ^ 2)) = _
      simp [sign, hx]
    · change sign false * ((2 * q) / (1 + q ^ 2)) = _
      simp [sign, hy]

private lemma norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simpa using plane_dist_sq x 0

def columns (a c d : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := vec (a * x 0 - d * c * x 1) (c * x 0 + d * a * x 1)
  map_add' x y := by apply vec_ext <;> simp [vec] <;> ring
  map_smul' t x := by apply vec_ext <;> simp [vec] <;> ring

private theorem columns_norm {a c d : ℝ} (hu : a ^ 2 + c ^ 2 = 1) (hd : d ^ 2 = 1) (x : Plane) :
    ‖columns a c d x‖ = ‖x‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [norm_sq, norm_sq]
  change (a * x 0 - d * c * x 1) ^ 2 + (c * x 0 + d * a * x 1) ^ 2 = _
  linear_combination (x 0 ^ 2 + d ^ 2 * x 1 ^ 2) * hu + (x 1 ^ 2) * hd

/-- This is `R = Q⁻¹`, matching the frame used for the Minkowski sum. -/
def orthogonal (σ δ : Bool) (q : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  let L : Plane →ₗᵢ[ℝ] Plane :=
    ⟨columns (chartX σ q) (chartY σ q) (sign δ),
      by exact columns_norm (chart_unit σ q) (sign_sq δ)⟩
  L.toLinearIsometryEquiv rfl

theorem orthogonal_apply (σ δ : Bool) (q : ℝ) (x : Plane) :
    orthogonal σ δ q x =
      vec (chartX σ q * x 0 - sign δ * chartY σ q * x 1)
        (chartY σ q * x 0 + sign δ * chartX σ q * x 1) := rfl

private lemma columns_orientation {a b c d : ℝ}
    (hu : a ^ 2 + c ^ 2 = 1) (hv : b ^ 2 + d ^ 2 = 1) (hp : a * b + c * d = 0) :
    ∃ δ : Bool, b = -(sign δ * c) ∧ d = sign δ * a := by
  let e := a * d - b * c
  have he : e ^ 2 = 1 := by
    dsimp [e]
    linear_combination (b ^ 2 + d ^ 2) * hu + hv - (a * b + c * d) * hp
  have hd : ∃ δ : Bool, sign δ = e := by
    have hh : (e - 1) * (e + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with h|h
    · exact ⟨true, by simp [sign]; linarith⟩
    · exact ⟨false, by simp [sign]; linarith⟩
  obtain ⟨δ, hδ⟩ := hd
  refine ⟨δ, ?_, ?_⟩
  · rw [hδ]
    dsimp [e]
    linear_combination -b * hu + a * hp
  · rw [hδ]
    dsimp [e]
    linear_combination -d * hu + c * hp

theorem orthogonal_surjective (R : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ (σ δ : Bool) (q : Icc (-1 : ℝ) 1), orthogonal σ δ q = R := by
  let u := vec 1 0
  let v := vec 0 1
  have hu : (R u) 0 ^ 2 + (R u) 1 ^ 2 = 1 := by
    rw [← norm_sq, R.norm_map, norm_sq]
    norm_num [u, vec]
  have hv : (R v) 0 ^ 2 + (R v) 1 ^ 2 = 1 := by
    rw [← norm_sq, R.norm_map, norm_sq]
    norm_num [v, vec]
  have hdist := plane_dist_sq (R u) (R v)
  rw [R.dist_map, plane_dist_sq] at hdist
  have hp : (R u) 0 * (R v) 0 + (R u) 1 * (R v) 1 = 0 := by
    have hu0 : u 0 = 1 := rfl
    have hu1 : u 1 = 0 := rfl
    have hv0 : v 0 = 0 := rfl
    have hv1 : v 1 = 1 := rfl
    rw [hu0, hu1, hv0, hv1] at hdist
    nlinarith
  obtain ⟨σ, q, hx, hy⟩ := circle_charts hu
  obtain ⟨δ, hb, hd⟩ := columns_orientation hu hv hp
  refine ⟨σ, δ, q, ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  have he : x = x 0 • u + x 1 • v := by apply vec_ext <;> simp [u, v, vec]
  have hr : R x = x 0 • R u + x 1 • R v := by
    exact (congrArg R he).trans (by rw [map_add, map_smul, map_smul])
  rw [orthogonal_apply, hr, hx, hy]
  apply vec_ext <;> simp [vec, hb, hd] <;> ring

/-- The discrete choices are an edge, a semicircle and the orientation sign. -/
abbrev ChartIndex := Fin 3 × Bool × Bool
abbrev Rectangle := Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1
abbrev Chart := ChartIndex × Rectangle

def directionsAt (T : Triangle) (c : Chart) : Directions T :=
  (cyclic T c.1.1).directions (orthogonal c.1.2.1 c.1.2.2 c.2.1).symm
    ⟨c.2.2.val, c.2.2.property.1⟩ c.2.2.property.2

theorem chart_covers {T : Triangle} (p : Packing T) :
    ∃ (c : Chart) (P : Body), (directionsAt T c).Fits P ∧
      2 * area P / (directionsAt T c).A = coverage p := by
  obtain ⟨n, Q, s, hs, P, hf, ha⟩ := all_packings p
  obtain ⟨σ, δ, q, hq⟩ := orthogonal_surjective Q.symm
  let c : Chart := ((n, σ, δ), q, ⟨s, s.property, hs⟩)
  have he : directionsAt T c = (cyclic T n).directions Q s hs := by
    change (cyclic T n).directions (orthogonal σ δ q).symm s hs = _
    rw [hq, LinearIsometryEquiv.symm_symm]
  exact ⟨c, P, he ▸ hf, ha⟩

end
end VibeMath.MixedArea

-- From VibeMath/CoordinateTests.lean

/-!
# Rational formulas over the input field

The only constants required by the sign tests are in the field generated by
the six vertex coordinates. We use normalized square coordinates `(q,u)`, with
the separator height `s = (u+1)/2`.
-/

namespace VibeMath.MixedArea.Exact
noncomputable section
open Set Polynomial OMA.S_mo_352563 VibeMath.Algebraic

def input (T : Triangle) : Subfield ℝ :=
  Subfield.closure (range fun w : Fin 3 × Fin 2 ↦ T.points w.1 w.2)

def InField (K : Subfield ℝ) (v : Plane) := ∀ i, v i ∈ K

theorem input_vertex (T : Triangle) (i : Fin 3) : InField (input T) (T.points i) :=
  fun j ↦ Subfield.subset_closure ⟨(i, j), rfl⟩

theorem edge_input (T : Triangle) (n : Fin 3) :
    InField (input T) (cyclic T n).i ∧ InField (input T) (cyclic T n).j ∧
      InField (input T) (cyclic T n).k := by
  fin_cases n
  · exact ⟨input_vertex T 0, input_vertex T 1, input_vertex T 2⟩
  · exact ⟨input_vertex T 1, input_vertex T 2, input_vertex T 0⟩
  · exact ⟨input_vertex T 2, input_vertex T 0, input_vertex T 1⟩

variable {K : Subfield ℝ}

lemma InField.sub {v w : Plane} (hv : InField K v) (hw : InField K w) : InField K (v - w) :=
  fun i ↦ K.sub_mem (hv i) (hw i)

lemma cross_mem {v w : Plane} (hv : InField K v) (hw : InField K w) : cross v w ∈ K :=
  K.sub_mem (K.mul_mem (hv 0) (hw 1)) (K.mul_mem (hv 1) (hw 0))

structure FrameOver (K : Subfield ℝ) (B : BasisMap) : Prop where
  fst : InField K (B (1, 0))
  snd : InField K (B (0, 1))
  nz : cross (B (1, 0)) (B (0, 1)) ≠ 0

lemma FrameOver.factor_mem {B : BasisMap} (h : FrameOver K B) : factor B ∈ K := by
  rw [factor, jac_eq]
  have hc := cross_mem h.fst h.snd
  rcases le_total 0 (cross (B (1, 0)) (B (0, 1))) with ha|ha
  · rwa [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha]
    exact K.neg_mem hc

lemma edge_frame (T : Triangle) (n : Fin 3) : FrameOver (input T) (cyclic T n).basis := by
  let e := cyclic T n
  have h₁ : e.basis (1, 0) = e.j - e.i := by simp [Edge.basis_apply]
  have h₂ : e.basis (0, 1) = e.k - e.i := by simp [Edge.basis_apply]
  obtain ⟨hi, hj, hk⟩ := edge_input T n
  constructor
  · rw [h₁]
    exact hj.sub hi
  · rw [h₂]
    exact hk.sub hi
  · rw [h₁, h₂, ← abs_pos, ← jac_eq]
    exact jac_pos_of_image e.image

theorem FrameOver.inverse {B : BasisMap} (h : FrameOver K B) (v : Plane) :
    xf B v = cross v (B (0, 1)) / cross (B (1, 0)) (B (0, 1)) ∧
    yf B v = cross (B (1, 0)) v / cross (B (1, 0)) (B (0, 1)) := by
  obtain ⟨z, rfl⟩ := B.surjective v
  have he : B z = z.1 • B (1, 0) + z.2 • B (0, 1) := by
    simpa [frame] using basis_frame B 0 z
  change (B.symm (B z)).1 = _ ∧ (B.symm (B z)).2 = _
  rw [B.symm_apply_apply, eq_div_iff h.nz, eq_div_iff h.nz, he]
  simp [cross]
  constructor <;> ring

abbrev Scalar (K : Subfield ℝ) (f : Point → ℝ) :=
  Formula (R := Tower K) (atPoint K.subtype) f
abbrev Vector (K : Subfield ℝ) (v : Point → Plane) :=
  ∀ i, Scalar K (fun z ↦ v z i)

def polynomial (K : Subfield ℝ) (p : Tower K) :
    Scalar K (fun z ↦ atPoint K.subtype z p) :=
  Formula.atom (R := Tower K) (atPoint K.subtype) p

def scalar {a : ℝ} (h : a ∈ K) : Scalar K (fun _ ↦ a) :=
  (polynomial K (C (C (C (⟨a, h⟩ : K))))).congr
    fun z ↦ by simp [atPoint]

def vector {v : Plane} (hv : InField K v) : Vector K (fun _ ↦ v) := fun i ↦ scalar (hv i)

def valFormula (K : Subfield ℝ) : Scalar K Point.v :=
  (polynomial K (C (C X))).congr fun z ↦ by simp [atPoint]

def qFormula (K : Subfield ℝ) : Scalar K (fun z ↦ z.q.val) :=
  (polynomial K (C X)).congr fun z ↦ by simp [atPoint]

def height (u : window) : Icc (0 : ℝ) 1 :=
  ⟨(u.val + 1) / 2, by constructor <;> linarith [u.property.1, u.property.2]⟩

def heightFormula (K : Subfield ℝ) : Scalar K (fun z ↦ (height z.u).val) :=
  (((polynomial K X).add (Formula.one _)).div (Formula.two _)).congr
    fun z ↦ by simp [atPoint, height]

def signFormula (K : Subfield ℝ) (b : Bool) : Scalar K (fun _ ↦ sign b) := by
  cases b
  · exact (Formula.one _).neg
  · exact Formula.one _

def vecFormula {f g : Point → ℝ} (hf : Scalar K f) (hg : Scalar K g) :
    Vector K (fun z ↦ vec (f z) (g z)) := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact hf
  · have hi' : i = 1 := by omega
    subst i
    exact hg

def orthoFormula {v : Point → Plane} (hv : Vector K v) (σ δ : Bool) :
    Vector K (fun z ↦ orthogonal σ δ z.q (v z)) := by
  let q := qFormula K
  let den := (Formula.one _).add q.sq
  let a := (signFormula K σ).mul (((Formula.one _).sub q.sq).div den)
  let b := (signFormula K σ).mul (((Formula.two _).mul q).div den)
  let d := signFormula K δ
  exact vecFormula ((a.mul (hv 0)).sub ((d.mul b).mul (hv 1)))
    ((b.mul (hv 0)).add ((d.mul a).mul (hv 1)))

def crossFormula {v w : Point → Plane} (hv : Vector K v) (hw : Vector K w) :
    Scalar K (fun z ↦ cross (v z) (w z)) :=
  ((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))

def xFormula {B : BasisMap} (h : FrameOver K B) {v : Point → Plane} (hv : Vector K v) :
    Scalar K (fun z ↦ xf B (v z)) :=
  ((crossFormula hv (vector h.snd)).div (scalar (cross_mem h.fst h.snd))).congr
    fun _ ↦ (h.inverse _).1.symm

def yFormula {B : BasisMap} (h : FrameOver K B) {v : Point → Plane} (hv : Vector K v) :
    Scalar K (fun z ↦ yf B (v z)) :=
  ((crossFormula (vector h.fst) hv).div (scalar (cross_mem h.fst h.snd))).congr
    fun _ ↦ (h.inverse _).2.symm

def maxFormula {f : Point → Form} {v : Point → Fin 3 → Plane}
    (h : ∀ i, Scalar K (fun z ↦ f z (v z i))) :
    Scalar K (fun z ↦ vertexMax (f z) (v z)) :=
  (h 0).max ((h 1).max (h 2))

def costFormula {B : BasisMap} (h : FrameOver K B) {v : Point → Fin 3 → Plane}
    (hv : ∀ i, Vector K (fun z ↦ v z i)) {s : Point → ℝ} (hs : Scalar K s) :
    Scalar K (fun z ↦ vertexCost B (s z) (v z)) := by
  let x := fun i ↦ xFormula h (hv i)
  let y := fun i ↦ yFormula h (hv i)
  let ht := maxFormula (f := fun z ↦ roof B (s z)) (v := v) (K := K)
    (fun i ↦ (x i).add (hs.mul (y i)))
  let hx := maxFormula (f := fun _ ↦ -xf B) (v := v) (K := K) (fun i ↦ (x i).neg)
  let hy := maxFormula (f := fun _ ↦ -yf B) (v := v) (K := K) (fun i ↦ (y i).neg)
  exact (ht.add hx).add (hs.mul hy)

end
end VibeMath.MixedArea.Exact

-- From VibeMath/ChartTests.lean

/-!
# Exact sign tests for a direction chart

The second triangle and its subtriangle are obtained by applying the rational
orthogonal map to the three original vertices, with the second vertex of the
subtriangle replaced by the point at separator height `s` on the base.
-/

namespace VibeMath.MixedArea.Exact
noncomputable section
open Set OMA.S_mo_352563 VibeMath.Algebraic
open scoped NNReal Matrix

def chart (i : ChartIndex) (z : Point) : Chart := (i, z.q, height z.u)

theorem chart_surjective (c : Chart) (v : ℝ) :
    ∃ z : Point, z.v = v ∧ chart c.1 z = c := by
  rcases c with ⟨i, q, s⟩
  let u : window := ⟨2 * s.val - 1, by constructor <;> linarith [s.property.1, s.property.2]⟩
  have hs : height u = s := Subtype.ext (by change (2 * s.val - 1 + 1) / 2 = s.val; ring)
  exact ⟨⟨v, q, u⟩, rfl, by simp [chart, hs]⟩

variable {T : Triangle}

def corners (e : Edge T) (t : ℝ) : Fin 3 → Plane := ![e.j, t • (e.i - e.j) + e.j, e.k]

theorem second_corners (e : Edge T) (Q : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ≥0) (hs : s ≤ 1)
    (t : ℝ) :
    vertices (e.directions Q s hs).secondBasis (e.directions Q s hs).secondOrigin t =
      fun i ↦ Q.symm (corners e t i) := by
  funext i
  fin_cases i <;>
    simp [vertices, Edge.directions, Directions.secondBasis, Directions.secondOrigin,
      Directions.endpoint, flip, corners, Edge.basis_apply, map_sub]
  module

variable (T : Triangle) (i : ChartIndex)

def frameAt (z : Point) := directionsAt T (chart i z)

def cornerFormula {t : Point → ℝ} (ht : Scalar (input T) t) (m : Fin 3) :
    Vector (input T) (fun z ↦ corners (cyclic T i.1) (t z) m) := by
  have hi := (edge_input T i.1).1
  have hj := (edge_input T i.1).2.1
  have hk := (edge_input T i.1).2.2
  by_cases h₀ : m = 0
  · subst m
    exact vector hj
  by_cases h₁ : m = 1
  · subst m
    exact fun n ↦ (ht.mul (scalar ((hi.sub hj) n))).add (scalar (hj n))
  have h₂ : m = 2 := by omega
  subst m
  exact vector hk

def secondFormula {t : Point → ℝ} (ht : Scalar (input T) t) (m : Fin 3) :
    Vector (input T) (fun z ↦ vertices (frameAt T i z).secondBasis
      (frameAt T i z).secondOrigin (t z) m) :=
  fun n ↦ (orthoFormula (cornerFormula T i ht m) i.2.1 i.2.2 n).congr fun z ↦ by
    dsimp only [frameAt, directionsAt, chart]
    erw [second_corners]
    rfl

def matrixFormula {K : Subfield ℝ} {C a b d e : Point → ℝ}
    (hC : Scalar K C) (ha : Scalar K a) (hb : Scalar K b) (hd : Scalar K d) (he : Scalar K e)
    (m n : Fin 3) : Scalar K (fun z ↦ matrixOf (C z) (a z) (b z) (d z) (e z) m n) := by
  match m, n with
  | 0, 0 => exact hC
  | 0, 1 => exact ha
  | 0, 2 => exact hC.add hb
  | 1, 0 => exact ha
  | 1, 1 => exact hC
  | 1, 2 => exact hC.add hd
  | 2, 0 => exact hC.add hb
  | 2, 1 => exact hC.add hd
  | 2, 2 => exact hC.add ((Formula.two _).mul he)

def gramFormula (m n : Fin 3) :
    Scalar (input T) (fun z ↦ gram (frameAt T i z).generators m n) := by
  let s := heightFormula (input T)
  let t := (Formula.one _).sub s
  let rt := secondFormula T i (Formula.one _)
  let rv := secondFormula T i t
  let h := edge_frame T i.1
  let C := scalar h.factor_mem
  let a := C.mul (costFormula h rt (Formula.one _))
  let b := C.mul (costFormula h rv (Formula.one _))
  let d := C.mul (costFormula h rt s)
  let e := C.mul (costFormula h rv s)
  apply (matrixFormula C a b d e m n).congr
  intro z
  rw [Directions.gram_vertex, Directions.vertexMatrix, fromVertices,
    ← (frameAt T i z).factors.1]
  rfl

/-- The two-dimensional decision problem, with the value as the base variable. -/
def Below (z : Point) : Prop :=
  let D := gram (frameAt T i z).generators
  ∀ I ∈ Faces.faces, Faces.Retained D I → Faces.score D I ≤ z.v

def decideBelow : Decision (R := Tower (input T)) (atPoint (input T).subtype) (Below T i) :=
  Faces.testBound (gramFormula T i) (valFormula (input T))

end
end VibeMath.MixedArea.Exact

-- From VibeMath/Continuity.lean

/-!
# Attainment on the closed direction charts

The matrix is continuous even when a vertex attaining a support changes.
The maximum of the quadratic form over the compact weights simplex is therefore
continuous. This gives attainment before any use of the finite root procedure.
-/

namespace VibeMath.MixedArea
noncomputable section
open Set OMA.S_mo_352563
open scoped NNReal Matrix

variable (T : Triangle)

/-- The objective of the outer minimization. -/
def value (c : Chart) : ℝ :=
  let D := directionsAt T c
  area (D.W D.weights)

private theorem continuous_ortho (σ δ : Bool) {v : Rectangle → Plane} (hv : Continuous v) :
    Continuous (fun r : Rectangle ↦ orthogonal σ δ r.1 (v r)) := by
  have hc (x y : ℝ) : vec x y = x • vec 1 0 + y • vec 0 1 := by
    apply vec_ext <;> simp [vec]
  simp only [orthogonal_apply, chartX, chartY]
  conv => enter [1, r]; rw [hc]
  fun_prop (disch := intro x; positivity)

private theorem continuous_second_vertices (i : ChartIndex) {t : Rectangle → ℝ}
    (ht : Continuous t) (m : Fin 3) :
    Continuous fun r : Rectangle ↦ vertices (directionsAt T (i, r)).secondBasis
      (directionsAt T (i, r)).secondOrigin (t r) m := by
  have he (r : Rectangle) :
      vertices (directionsAt T (i, r)).secondBasis
          (directionsAt T (i, r)).secondOrigin (t r) m =
        orthogonal i.2.1 i.2.2 r.1 (Exact.corners (cyclic T i.1) (t r) m) := by
    dsimp only [directionsAt]
    erw [Exact.second_corners]
    rfl
  simp_rw [he]
  apply continuous_ortho
  fin_cases m <;> dsimp [Exact.corners] <;> fun_prop

private theorem continuous_cost (B : BasisMap) {s : Rectangle → ℝ} (hs : Continuous s)
    {v : Rectangle → Fin 3 → Plane} (hv : ∀ m, Continuous fun r ↦ v r m) :
    Continuous fun r ↦ vertexCost B (s r) (v r) := by
  simp only [vertexCost, vertexMax, roof, add_apply,
    smul_apply, smul_eq_mul]
  fun_prop

theorem continuous_gram (i : ChartIndex) (m n : Fin 3) :
    Continuous fun r : Rectangle ↦ gram (directionsAt T (i, r)).generators m n := by
  let D (r : Rectangle) := directionsAt T (i, r)
  let rt (r : Rectangle) := vertices (D r).secondBasis (D r).secondOrigin 1
  let rv (r : Rectangle) := vertices (D r).secondBasis (D r).secondOrigin (D r).other
  have hs : Continuous (fun r : Rectangle ↦ ((D r).s : ℝ)) := by
    change Continuous fun r : Rectangle ↦ r.2.val
    fun_prop
  have ho : Continuous (fun r : Rectangle ↦ ((D r).other : ℝ)) := continuous_const.sub hs
  have ht (j) : Continuous (fun r ↦ rt r j) := continuous_second_vertices T i continuous_const j
  have hv (j) : Continuous (fun r ↦ rv r j) := continuous_second_vertices T i ho j
  let B := (cyclic T i.1).basis
  let C := factor B
  have h₁ := continuous_cost B (s := fun _ ↦ 1) continuous_const ht
  have h₂ := continuous_cost B (s := fun _ ↦ 1) continuous_const hv
  have h₃ := continuous_cost B hs ht
  have h₄ := continuous_cost B hs hv
  have h (r : Rectangle) :
      gram (directionsAt T (i, r)).generators =
        matrixOf C (C * vertexCost B 1 (rt r)) (C * vertexCost B 1 (rv r))
          (C * vertexCost B (D r).s (rt r)) (C * vertexCost B (D r).s (rv r)) := by
    rw [Directions.gram_vertex, Directions.vertexMatrix, fromVertices,
      ← (directionsAt T (i, r)).factors.1]
    rfl
  simp_rw [h]
  have hC : Continuous (fun _ : Rectangle ↦ C) := continuous_const
  match m, n with
  | 0, 0 => exact hC
  | 0, 1 => exact hC.mul h₁
  | 0, 2 => exact hC.add (hC.mul h₂)
  | 1, 0 => exact hC.mul h₁
  | 1, 1 => exact hC
  | 1, 2 => exact hC.add (hC.mul h₃)
  | 2, 0 => exact hC.add (hC.mul h₂)
  | 2, 1 => exact hC.add (hC.mul h₃)
  | 2, 2 => exact hC.add (continuous_const.mul (hC.mul h₄))

theorem continuous_weighted_area (i : ChartIndex) :
    Continuous (fun z : Rectangle × (Fin 3 → ℝ≥0) ↦ area ((directionsAt T (i, z.1)).W z.2)) := by
  let G (r : Rectangle) := (directionsAt T (i, r)).generators
  have hc (m n : Fin 3) : Continuous fun r ↦ gram (G r) m n := continuous_gram T i m n
  have he (z : Rectangle × (Fin 3 → ℝ≥0)) :
      area ((directionsAt T (i, z.1)).W z.2) =
        (∑ j, realWeights z.2 j * (gram (G z.1) *ᵥ realWeights z.2) j) / 2 := by
    rw [gram_area]
    exact (mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)).symm
  simp_rw [he]
  simp only [Matrix.mulVec, dotProduct, realWeights]
  have hc' (m n : Fin 3) : Continuous
      fun z : Rectangle × (Fin 3 → ℝ≥0) ↦ gram (G z.1) m n := (hc m n).comp continuous_fst
  fun_prop

theorem continuous_value (i : ChartIndex) : Continuous fun r : Rectangle ↦ value T (i, r) := by
  let f := fun (r : Rectangle) w ↦ area ((directionsAt T (i, r)).W w)
  have he (r : Rectangle) : value T (i, r) = sSup (f r '' Weights) := by
    let D := directionsAt T (i, r)
    refine IsGreatest.csSup_eq (s := f r '' Weights) (a := value T (i, r)) ?_ |>.symm
    refine ⟨⟨D.weights, D.weights_max.1, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact D.weights_max.2 w hw
  simp_rw [he]
  exact (isCompact_stdSimplex ℝ≥0 (Fin 3)).continuous_sSup (f := f)
    (continuous_weighted_area T i)

theorem exists_min_chart : ∃ c : Chart, ∀ d : Chart, value T c ≤ value T d := by
  have he (i : ChartIndex) : ∃ r : Rectangle,
      ∀ s : Rectangle, value T (i, r) ≤ value T (i, s) := by
    have hn : (univ : Set Rectangle).Nonempty :=
      ⟨(⟨0, by constructor <;> norm_num⟩, ⟨0, le_rfl, zero_le_one⟩), mem_univ _⟩
    obtain ⟨r, _, hr⟩ := isCompact_univ.exists_isMinOn hn (continuous_value T i).continuousOn
    exact ⟨r, fun _ ↦ hr (mem_univ _)⟩
  choose r hr using he
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i ↦ value T (i, r i))
    Finset.univ_nonempty
  exact ⟨(i, r i), fun d ↦ (hi d.1 (Finset.mem_univ _)).trans (hr d.1 d.2)⟩

end
end VibeMath.MixedArea

-- From VibeMath/FixedDirections.lean

/-!
# The fixed-direction theorem in the plane

Each coordinate minimum gives a contact point on a closed side of the
triangle. The packing has the requested orthogonal part and separating
direction and realizes the largest coverage for those directions.
-/

namespace VibeMath.MixedArea
noncomputable section
open Set OMA.S_mo_352563
open scoped NNReal

private theorem side_contacts (B : BasisMap) (o : Plane) (P : Body) (h : cost B 1 P ≤ 1) :
    let S := shift B o (anchor B P) '' (P : Set Plane)
    (S ∩ segment ℝ o (B (1, 0) + o)).Nonempty ∧
    (S ∩ segment ℝ o (B (0, 1) + o)).Nonempty := by
  obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := anchor_contacts B P
  have onSide (z : Plane) (hz : z ∈ P) (v : XY) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (he : t • v = B.symm z + anchor B P) :
      (shift B o (anchor B P) '' (P : Set Plane) ∩ segment ℝ o (B v + o)).Nonempty := by
    refine ⟨_, mem_image_of_mem _ hz, ?_⟩
    rw [segment_eq_image']
    refine ⟨t, ht, ?_⟩
    dsimp only
    rw [add_sub_cancel_right, ← map_smul, he, add_comm, shift_apply]
  constructor
  · obtain ⟨ha, _, _, hc⟩ := (anchor_placed B 1 P h y hy).1
    apply onSide y hy _ (B.symm y + anchor B P).1 ⟨ha, by linarith⟩
    exact Prod.ext (mul_one _) ((mul_zero _).trans ey.symm)
  · obtain ⟨_, hb, hc, _⟩ := (anchor_placed B 1 P h x hx).1
    apply onSide x hx _ (B.symm x + anchor B P).2 ⟨hb, hc⟩
    exact Prod.ext ((mul_zero _).trans ex.symm) (mul_one _)

private theorem map_contact (Q : Plane ≃ₗᵢ[ℝ] Plane) {S : Set Plane} {a b : Plane}
    (h : (S ∩ segment ℝ a b).Nonempty) :
    (Q '' S ∩ segment ℝ (Q a) (Q b)).Nonempty := by
  obtain ⟨x, hx, u, v, hu, hv, hs, he⟩ := h
  exact ⟨Q x, mem_image_of_mem _ hx, u, v, hu, hv, hs,
    by rw [← map_smul, ← map_smul, ← map_add, he]⟩

namespace Directions
variable {T : Triangle} (D : Directions T)

def thirdVertex := D.basis (0, 1) + D.origin

/-- The low copy touches the two sides at the low vertex and the high
copy touches both sides at the high vertex. All four contacts are on segments. -/
theorem contacts (w : Fin 3 → ℝ≥0) (hw : D.Maximizes w) :
    let p := D.construct w hw
    let S := p.piece
    let U := p.motion '' S
    (S ∩ segment ℝ D.origin D.endpoint).Nonempty ∧
    (S ∩ segment ℝ D.origin D.thirdVertex).Nonempty ∧
    (U ∩ segment ℝ D.endpoint D.origin).Nonempty ∧
    (U ∩ segment ℝ D.endpoint D.thirdVertex).Nonempty := by
  let P := D.candidate w
  obtain ⟨ha, hb, _⟩ := (D.costs P).mp (D.candidate_spec hw).1
  obtain ⟨h₁, h₂⟩ := side_contacts D.basis D.origin P ha
  obtain ⟨h₃, h₄⟩ := side_contacts D.secondBasis D.secondOrigin P hb
  have h₅ := map_contact D.orthogonalPart h₃
  have h₆ := map_contact D.orthogonalPart h₄
  have ho : D.orthogonalPart D.secondOrigin = D.endpoint := by simp [secondOrigin]
  have hi : D.orthogonalPart (D.secondBasis (1, 0) + D.secondOrigin) = D.origin := by
    rw [D.second_world]
    simp [swapCoord]
  have hk : D.orthogonalPart (D.secondBasis (0, 1) + D.secondOrigin) = D.thirdVertex := by
    rw [D.second_world]
    simp [swapCoord, thirdVertex]
  rw [ho, hi, image_image] at h₅
  rw [ho, hk, image_image] at h₆
  refine ⟨h₁, h₂, ?_⟩
  dsimp only [construct, arrange]
  rw [D.transport_image]
  exact ⟨h₅, h₆⟩

theorem construct_prescribed (w : Fin 3 → ℝ≥0) (hw : D.Maximizes w) :
    D.Prescribed (D.construct w hw) := by
  let P := D.candidate w
  refine ⟨fun x y ↦ (D.transport_sub P x y).symm, cost D.basis D.s P, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change D.level (D.first P x) ≤ _ ∧ _ ≤ D.level (D.transport P (D.first P x))
  rw [D.transport_first]
  exact (D.anchored_bounds P (D.candidate_spec hw).1 hx).2.2

/-- The maximum over actual packings with the prescribed directions is attained
by the scaled and anchored Minkowski sum, with the claimed value. -/
theorem fixed_optimum (w : Fin 3 → ℝ≥0) (hw : D.Maximizes w) :
    D.Prescribed (D.construct w hw) ∧
    coverage (D.construct w hw) = 2 * D.A / area (D.W w) ∧
    ∀ p : Packing T, D.Prescribed p → coverage p ≤ coverage (D.construct w hw) := by
  refine ⟨D.construct_prescribed w hw, D.coverage_construct w hw, fun p hp ↦ ?_⟩
  rw [← ofPacking_area p]
  exact D.construct_optimal w hw _ (D.fits_of_prescribed p hp)

end Directions
end
end VibeMath.MixedArea

-- From VibeMath/Optimal.lean

/-!
# The maximizing pair for every nondegenerate triangle

Minimize the maximum area of the weighted polygon over the twelve two-dimensional
charts. Continuity on each compact rectangle gives a minimum. Select directions
from finitely many polynomial root samples and compare with every packing.
-/

namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563
open scoped NNReal Pointwise

variable (T : Triangle)

theorem value_pos (c : Chart) : 0 < value T c :=
  (directionsAt T c).W_pos (directionsAt T c).weights_max

theorem value_eq {c : Chart} {w : Fin 3 → ℝ≥0} (hw : (directionsAt T c).Maximizes w) :
    value T c = area ((directionsAt T c).W w) :=
  le_antisymm (hw.2 _ (directionsAt T c).weights_max.1)
    ((directionsAt T c).weights_max.2 _ hw.1)

def atChart (c : Chart) : Packing T :=
  let D := directionsAt T c
  D.construct D.weights D.weights_max

theorem coverage_atChart (c : Chart) :
    coverage (atChart T c) = 2 * volume.real T.closedInterior / value T c :=
  (directionsAt T c).coverage_construct _ (directionsAt T c).weights_max

theorem chart_dominates (p : Packing T) : ∃ c : Chart, coverage p ≤ coverage (atChart T c) := by
  obtain ⟨c, P, hfit, hcov⟩ := chart_covers p
  rw [← hcov]
  exact ⟨c, (directionsAt T c).construct_optimal _ (directionsAt T c).weights_max P hfit⟩

/-- A chart is globally optimal exactly when its inner maximum is smallest. -/
theorem optimal_iff_min (c : Chart) :
    (∀ p : Packing T, coverage p ≤ coverage (atChart T c)) ↔
      ∀ d : Chart, value T c ≤ value T d := by
  have hpos : 0 < 2 * volume.real T.closedInterior := mul_pos (by norm_num) (triangle_area_pos T)
  constructor
  · intro h d
    have he := h (atChart T d)
    rw [coverage_atChart, coverage_atChart, div_le_div_iff₀ (value_pos T d) (value_pos T c)] at he
    exact (mul_le_mul_iff_right₀ hpos).mp he
  · intro h p
    obtain ⟨d, hd⟩ := chart_dominates T p
    apply hd.trans
    rw [coverage_atChart, coverage_atChart]
    exact div_le_div_of_nonneg_left hpos.le (value_pos T c) (h d)

namespace Exact
open VibeMath.Algebraic

/-- Every comparison in the predicate is necessary, even for tied maxima. -/
theorem below_iff (i : ChartIndex) (z : Point) :
    Below T i z ↔ 2 * value T (chart i z) ≤ z.v := by
  let D := frameAt T i z
  rw [Below, Faces.upper_iff]
  constructor
  · exact fun h ↦ h _ D.weights_max.1
  · intro h v hv
    exact (mul_le_mul_of_nonneg_left (D.weights_max.2 v hv) (by norm_num : (0 : ℝ) ≤ 2)).trans h

theorem chart_count : Fintype.card ChartIndex = 12 := by decide

/-- Project and lift on each of the twelve charts. Superfluous samples are harmless. -/
def trials : Finset Chart :=
  Finset.univ.biUnion fun i : ChartIndex ↦
    (candidates (input T).subtype (decideBelow T i).tests).image (chart i)

/-- Some sampled directions attain the true global minimum. -/
theorem trials_complete :
    ∃ c ∈ trials T, ∀ d : Chart, value T c ≤ value T d := by
  obtain ⟨c, hc⟩ := exists_min_chart T
  obtain ⟨z, hv, he⟩ := chart_surjective c (2 * value T c)
  have hz : Below T c.1 z := by rw [below_iff, hv, he]
  have hm (w : Point) (hw : Below T c.1 w) : z.v ≤ w.v := by
    rw [hv]
    exact (mul_le_mul_of_nonneg_left (hc _) (by norm_num : (0 : ℝ) ≤ 2)).trans
      ((below_iff T _ _).mp hw)
  let b := decideBelow T c.1
  obtain ⟨w, hw, hwv, hb⟩ := minimum_sample (input T).subtype b.tests (Below T c.1)
    (fun x y h ↦ (b.spec x y h).mp) z hz hm
  have hl := (below_iff T _ _).mp hb
  rw [hwv, hv] at hl
  refine ⟨chart c.1 w, Finset.mem_biUnion.mpr
    ⟨c.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩, fun d ↦ ?_⟩
  exact ((mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp hl).trans (hc d)

theorem trials_nonempty : (trials T).Nonempty := by
  obtain ⟨c, hc, _⟩ := trials_complete T
  exact ⟨c, hc⟩

theorem retained_at (c : Chart) :
    (Faces.retained (directionsAt T c).vertexMatrix).Nonempty := by
  rw [← Directions.gram_vertex]
  exact Faces.retained_nonempty _

/-- The largest retained score computed from vertex data alone is twice the inner area. -/
def evaluate (c : Chart) : ℝ :=
  let D := (directionsAt T c).vertexMatrix
  (Faces.retained D).sup' (retained_at T c) (Faces.score D)

theorem evaluate_eq (c : Chart) : evaluate T c = 2 * value T c := by
  let D := directionsAt T c
  apply le_antisymm
  · refine Finset.sup'_le (retained_at T c) _ ?_
    intro I hi
    have hr := (Finset.mem_filter.mp hi).2
    rw [← Directions.gram_vertex] at hr ⊢
    obtain ⟨hw, he⟩ := Faces.retained_spec hr
    exact he.symm.trans_le (mul_le_mul_of_nonneg_left (D.weights_max.2 _ hw) (by norm_num))
  · obtain ⟨I, hi, hr, hm⟩ := Faces.retained_max D.generators
    have hI : I ∈ Faces.retained D.vertexMatrix := by
      rw [← D.gram_vertex]
      exact Finset.mem_filter.mpr ⟨hi, hr⟩
    have hb := Finset.le_sup' (Faces.score D.vertexMatrix) hI
    apply le_trans _ hb
    rw [← D.gram_vertex]
    exact hm _ D.weights_max.1

end Exact

/-- Select the least score from the finite list. Ties may be resolved arbitrarily. -/
def minimizingChart : Chart :=
  (Finset.exists_min_image _ (Exact.evaluate T) (Exact.trials_nonempty T)).choose

theorem minimizingChart_mem : minimizingChart T ∈ Exact.trials T :=
  (Finset.exists_min_image _ (Exact.evaluate T) (Exact.trials_nonempty T)).choose_spec.1

theorem minimizingChart_spec (d : Chart) : value T (minimizingChart T) ≤ value T d := by
  obtain ⟨c, hc, hm⟩ := Exact.trials_complete T
  have he : Exact.evaluate T (minimizingChart T) ≤ Exact.evaluate T c :=
    (Finset.exists_min_image _ (Exact.evaluate T) (Exact.trials_nonempty T)).choose_spec.2 c hc
  rw [Exact.evaluate_eq, Exact.evaluate_eq] at he
  exact ((mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp he).trans (hm d)

/-- Choose directions, maximize the area on the weights simplex, scale, then anchor. -/
def maximizingPair : Packing T := atChart T (minimizingChart T)

theorem maximizingPair_optimal (p : Packing T) :
    coverage p ≤ coverage (maximizingPair T) :=
  (optimal_iff_min T _).mpr (minimizingChart_spec T) p

/-- The four contacts in terms of the input vertices, in the selected cyclic order. -/
theorem maximizingPair_contacts :
    let e := cyclic T (minimizingChart T).1.1
    let p := maximizingPair T
    let S := p.piece
    let U := p.motion '' S
    (S ∩ segment ℝ e.i e.j).Nonempty ∧ (S ∩ segment ℝ e.i e.k).Nonempty ∧
    (U ∩ segment ℝ e.j e.i).Nonempty ∧ (U ∩ segment ℝ e.j e.k).Nonempty := by
  let D := directionsAt T (minimizingChart T)
  let e := cyclic T (minimizingChart T).1.1
  have hj : D.endpoint = e.j := by
    change e.basis (1, 0) + e.i = e.j
    simp [Edge.basis_apply]
  have hk : D.thirdVertex = e.k := by
    change e.basis (0, 1) + e.i = e.k
    simp [Edge.basis_apply]
  have h := D.contacts D.weights D.weights_max
  rw [hj, hk] at h
  exact h

theorem maximizingPair_coverage :
    coverage (maximizingPair T) = 2 * volume.real T.closedInterior / value T (minimizingChart T) :=
  coverage_atChart T _

/-- The manuscript's formula `2C / v`, with both terms computed from the vertex data. -/
theorem maximizingPair_formula :
    let c := minimizingChart T
    coverage (maximizingPair T) = 2 * factor (directionsAt T c).basis / Exact.evaluate T c := by
  dsimp only
  rw [maximizingPair_coverage, Exact.evaluate_eq, (directionsAt T _).factors.1]
  unfold Directions.A
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Any minimizing directions and any maximizing weights solve the original packing problem. -/
theorem optimal_for_any_minimizer (c : Chart) (hc : ∀ d : Chart, value T c ≤ value T d)
    (w : Fin 3 → ℝ≥0) (hw : (directionsAt T c).Maximizes w) (p : Packing T) :
    coverage p ≤ coverage ((directionsAt T c).construct w hw) := by
  apply ((optimal_iff_min T c).mpr hc p).trans
  rw [coverage_atChart, Directions.coverage_construct, value_eq T hw]
  exact le_rfl

theorem coverage_isGreatest :
    IsGreatest (range fun p : Packing T ↦ coverage p) (coverage (maximizingPair T)) := by
  refine ⟨⟨maximizingPair T, rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact maximizingPair_optimal T p

end
end VibeMath.MixedArea

open OMA.S_mo_352563 in
/-- The first existential assertion of the original problem, with the manuscript's witness. -/
theorem VibeMath.exists_maximizing_family :
    ∃ best : (T : Triangle) → Packing T,
      ∀ (T : Triangle) (p : Packing T), coverage p ≤ coverage (best T) :=
  ⟨VibeMath.MixedArea.maximizingPair, VibeMath.MixedArea.maximizingPair_optimal⟩

-- From VibeMath/Output.lean

/-!
# Finite coordinates for the returned pair

One label selects one corner of each of the four component triangles.
Their weighted sums give at most 81 generating points. Maximizing the two
negative coordinate forms on this list gives each anchoring translation.
-/

namespace VibeMath.MixedArea
noncomputable section
open Set OMA.S_mo_352563
open scoped NNReal Pointwise

abbrev Label := Fin 3 × Fin 3 × Fin 3 × Fin 3

def finiteSupport (f : Form) (v : Label → Plane) :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ f (v i)

theorem finiteSupport_eq (f : Form) (P : Body) (v : Label → Plane)
    (he : (P : Set Plane) = convexHull ℝ (range v)) :
    finiteSupport f v = maximum f P := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ ?_
    intro i _
    apply le_maximum
    change v i ∈ (P : Set Plane)
    rw [he]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  · obtain ⟨x, hx, hx'⟩ := (maximum_spec f P).1
    have h : (P : Set Plane) ⊆ {x | f x ≤ finiteSupport f v} := by
      rw [he]
      apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
      rintro _ ⟨i, rfl⟩
      exact Finset.le_sup' (fun j ↦ f (v j)) (Finset.mem_univ i)
    exact hx'.symm.trans_le (h hx)

def finiteAnchor (B : BasisMap) (v : Label → Plane) : XY :=
  (finiteSupport (-xf B) v, finiteSupport (-yf B) v)

theorem finiteAnchor_eq (B : BasisMap) (P : Body) (v : Label → Plane)
    (he : (P : Set Plane) = convexHull ℝ (range v)) :
    finiteAnchor B v = anchor B P := by
  simp [finiteAnchor, finiteSupport_eq _ P v he, anchor, xmin, ymin]

namespace Directions
variable {T : Triangle} (D : Directions T)

def winningFace (M : Gram) (h : (Faces.retained M).Nonempty) :=
  (Finset.exists_max_image _ (Faces.score M) h).choose

theorem faces_nonempty : (Faces.retained D.vertexMatrix).Nonempty := by
  rw [← D.gram_vertex]
  exact Faces.retained_nonempty _

/-- Solve the winning system using the matrix of vertex values. -/
def rowData : Faces.Vector :=
  Faces.solution D.vertexMatrix (winningFace D.vertexMatrix D.faces_nonempty)

theorem rowData_eq :
    D.rowData = Faces.solution (gram D.generators) (Faces.winner D.generators) := by
  unfold rowData
  generalize_proofs h
  revert h
  rw [← D.gram_vertex]
  intro h
  rfl

theorem rowData_spec :
    Faces.coords D.rowData = realWeights D.weights ∧
    D.rowData none = 2 * area (D.W D.weights) := by
  rw [D.rowData_eq]
  have hr := (Finset.mem_filter.mp (Faces.winner_spec D.generators).1).2
  exact ⟨funext (fun i ↦ (Real.coe_toNNReal _ (hr.2 i)).symm),
    (Faces.retained_spec hr).2.symm⟩

def ratio := factor D.basis / D.rowData none

theorem ratio_eq : D.ratio = (D.scale D.weights : ℝ) := by
  rw [ratio, D.factors.1, D.rowData_spec.2]
  change 2 * D.A / (2 * area (D.W D.weights)) = D.A / area (D.W D.weights)
  exact mul_div_mul_left _ _ (by norm_num)

def combinations (w : Fin 3 → ℝ) (a : Label) :=
  w 0 • vertices D.basis D.origin 1 a.1 +
  w 1 • vertices D.secondBasis D.secondOrigin 1 a.2.1 +
  w 2 • (vertices D.basis D.origin D.s a.2.2.1 +
    vertices D.secondBasis D.secondOrigin D.other a.2.2.2)

theorem combinations_range (w : Fin 3 → ℝ≥0) :
    range (D.combinations (realWeights w)) = D.sums w := by
  ext x
  constructor
  · rintro ⟨⟨a, b, c, d⟩, rfl⟩
    exact add_mem_add (add_mem_add (smul_mem_smul_set ⟨a, rfl⟩)
        (smul_mem_smul_set ⟨b, rfl⟩))
      (smul_mem_smul_set (add_mem_add ⟨c, rfl⟩ ⟨d, rfl⟩))
  · rintro ⟨_, ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, _, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩,
      _, ⟨_, ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(a, b, c, d), rfl⟩

def points (a : Label) := D.ratio • D.combinations (Faces.coords D.rowData) a

theorem points_hull :
    (D.candidate D.weights : Set Plane) = convexHull ℝ (range D.points) := by
  have hr : range D.points = D.ratio • range (D.combinations (Faces.coords D.rowData)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  rw [hr, D.ratio_eq, D.rowData_spec.1, D.combinations_range, convexHull_smul, ← D.W_hull]
  rfl

def firstPoints (a : Label) :=
  D.basis (D.basis.symm (D.points a) + finiteAnchor D.basis D.points) + D.origin

def secondPoints (a : Label) :=
  D.basis (swapCoord (D.secondBasis.symm (D.points a) + finiteAnchor D.secondBasis D.points)) +
    D.origin

/-- The hulls of the two coordinate lists are exactly the members of the constructed pair. -/
theorem output_hulls :
    let p := D.construct D.weights D.weights_max
    p.piece = convexHull ℝ (range D.firstPoints) ∧
    p.motion '' p.piece = convexHull ℝ (range D.secondPoints) := by
  let P := D.candidate D.weights
  have he (g : Plane ≃ᵢ Plane) :
      g '' (P : Set Plane) = convexHull ℝ (range (g ∘ D.points)) := by
    rw [range_comp, show (P : Set Plane) = _ from D.points_hull]
    exact g.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap.image_convexHull _
  have h₁ : D.first P ∘ D.points = D.firstPoints := by
    funext a
    rw [Function.comp_apply, first, shift_apply, firstPoints, finiteAnchor_eq _ _ _ D.points_hull]
  have h₂ : D.second P ∘ D.points = D.secondPoints := by
    funext a
    change D.orthogonalPart (shift _ _ _ (D.points a)) = _
    rw [shift_apply, D.second_world, secondPoints, finiteAnchor_eq _ _ _ D.points_hull]
  change D.first P '' (P : Set Plane) = _ ∧ D.transport P '' (D.first P '' (P : Set Plane)) = _
  rw [D.transport_image, he, he, h₁, h₂]
  exact ⟨rfl, rfl⟩

end Directions
end
end VibeMath.MixedArea

-- From VibeMath/Algebraic/Fields.lean

/-!
# Fields of the samples

All polynomial roots and midpoints used by the finite selection are algebraic
over any field over which the initial coefficients are algebraic.
-/

namespace VibeMath.Algebraic
noncomputable section
open Polynomial

variable {R Z : Type*} [CommRing R] {φ : R →+* ℝ} {L : Subfield ℝ}

/-- A rational formula evaluated in a subfield stays in the same subfield. -/
theorem Formula.mem {ρ : Z → R →+* ℝ} {f : Z → ℝ} (h : Formula ρ f)
    {z : Z} (hz : ∀ a, ρ z a ∈ L) : f z ∈ L := by
  obtain ⟨a, b, hx, _⟩ := h.spec (fun _ _ ↦ ∅) z z (fun _ _ ↦ .refl _)
  rw [hx.eq]
  exact L.div_mem (hz _) (hz _)

theorem extend_mem (h : ∀ a, φ a ∈ L) {x : ℝ} (hx : x ∈ L) (p : R[X]) :
    extend φ x p ∈ L := by
  change p.eval₂ φ x ∈ L
  rw [eval₂_eq_sum, Polynomial.sum_def]
  exact L.sum_mem fun _ _ ↦ L.mul_mem (h _) (L.pow_mem hx _)

abbrev realClosure (F : Type*) [Field F] [Algebra F ℝ] : Subfield ℝ :=
  (algebraicClosure F ℝ).toSubfield

variable {F : Type*} [Field F] [Algebra F ℝ]

theorem mem_realClosure {x : ℝ} : x ∈ realClosure F ↔ IsAlgebraic F x :=
  mem_algebraicClosure_iff

theorem root_mem (h : ∀ a, φ a ∈ realClosure F) {G : Finset R[X]} {x : ℝ}
    (hx : x ∈ rootsOf φ G) : x ∈ realClosure F := by
  obtain ⟨p, _, hn, he⟩ := mem_rootsOf.mp hx
  let K := algebraicClosure F ℝ
  let ψ : R →+* K := φ.codRestrict K h
  have hψ : (p.map ψ).map (algebraMap K ℝ) = p.map φ := by rw [map_map]; rfl
  have ha : IsAlgebraic K x := by
    refine ⟨p.map ψ, ?_, ?_⟩
    · intro hp
      rw [hp, Polynomial.map_zero] at hψ
      exact hn hψ.symm
    · rw [aeval_def, ← eval_map, hψ, he]
  exact mem_realClosure.mpr (ha.restrictScalars F)

theorem bounded_mem (h : ∀ a, φ a ∈ realClosure F) {G : Finset R[X]} {x : window}
    (hx : x ∈ boundedSamples φ G) : x.val ∈ realClosure F := by
  have hc : ∀ a ∈ cuts φ G, a ∈ realClosure F := by
    intro a ha
    simp only [cuts, Finset.mem_insert] at ha
    rcases ha with rfl|rfl|ha
    · exact (realClosure F).neg_mem (one_mem _)
    · exact one_mem _
    · exact root_mem h ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  change y.val ∈ realClosure F
  rcases Finset.mem_union.mp (Finset.mem_filter.mp y.property).1 with hy|hy
  · exact hc _ hy
  · obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hy
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    rw [← he]
    exact (realClosure F).div_mem ((realClosure F).add_mem (hc _ ha) (hc _ hb))
      (by simp)

theorem candidates_mem [DecidableEq R] (h : ∀ a, φ a ∈ realClosure F)
    {G : Finset (Tower R)} {z : Point} (hz : z ∈ candidates φ G) :
    z.v ∈ realClosure F ∧ z.q.val ∈ realClosure F ∧ z.u.val ∈ realClosure F ∧
      ∀ p, atPoint φ z p ∈ realClosure F := by
  obtain ⟨v, hv, hl⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨q, hq, hm⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
  have hv' := root_mem h hv
  have hq' := bounded_mem (extend_mem h hv') hq
  have hu' := bounded_mem (extend_mem (extend_mem h hv') hq') hu
  exact ⟨hv', hq', hu', extend_mem (extend_mem (extend_mem h hv') hq') hu'⟩

end
end VibeMath.Algebraic

-- From VibeMath/AlgebraicOutput.lean

/-!
# Algebraic coordinates of an optimal pair

The two finite lists can be constructed over the field generated by the input
and the root samples. In particular all their coordinates, as well as the
optimal coverage, are algebraic over the field generated by the vertices.
-/

namespace VibeMath.MixedArea
noncomputable section
open Set OMA.S_mo_352563 VibeMath.Algebraic
open scoped NNReal

namespace Exact
variable {K L : Subfield ℝ} {B : BasisMap} {T : Triangle} {D : Directions T}

lemma InField.mono {v : Plane} (hv : InField K v) (h : K ≤ L) : InField L v :=
  fun _ ↦ h (hv _)

lemma InField.add {v w : Plane} (hv : InField K v) (hw : InField K w) : InField K (v + w) :=
  fun i ↦ K.add_mem (hv i) (hw i)

lemma InField.smul {v : Plane} (hv : InField K v) {a : ℝ} (ha : a ∈ K) : InField K (a • v) :=
  fun i ↦ K.mul_mem ha (hv i)

lemma FrameOver.mono (h : FrameOver K B) (hle : K ≤ L) : FrameOver L B :=
  ⟨h.fst.mono hle, h.snd.mono hle, h.nz⟩

def PairIn (K : Subfield ℝ) (z : XY) := z.1 ∈ K ∧ z.2 ∈ K

lemma PairIn.add {v w : XY} (hv : PairIn K v) (hw : PairIn K w) : PairIn K (v + w) :=
  ⟨K.add_mem hv.1 hw.1, K.add_mem hv.2 hw.2⟩

lemma FrameOver.apply (h : FrameOver K B) {z : XY} (hz : PairIn K z) : InField K (B z) := by
  have he : B z = z.1 • B (1, 0) + z.2 • B (0, 1) := by
    simpa [frame] using basis_frame B 0 z
  rw [he]
  exact (h.fst.smul hz.1).add (h.snd.smul hz.2)

lemma FrameOver.coordinates (h : FrameOver K B) {v : Plane} (hv : InField K v) :
    PairIn K (B.symm v) := by
  change xf B v ∈ K ∧ yf B v ∈ K
  rw [(h.inverse _).1, (h.inverse _).2]
  exact ⟨K.div_mem (cross_mem hv h.snd) (cross_mem h.fst h.snd),
    K.div_mem (cross_mem h.fst hv) (cross_mem h.fst h.snd)⟩

lemma FrameOver.vertices_mem (h : FrameOver K B) {o : Plane} (ho : InField K o)
    {t : ℝ} (ht : t ∈ K) (i : Fin 3) : InField K (vertices B o t i) := by
  fin_cases i
  · exact ho
  · exact (h.apply (z := (t, 0)) ⟨ht, K.zero_mem⟩).add ho
  · exact h.snd.add ho

lemma support_mem (f : Form) {v : Label → Plane} (h : ∀ a, f (v a) ∈ K) :
    finiteSupport f v ∈ K := by
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image Finset.univ (fun i ↦ f (v i)) Finset.univ_nonempty
  have he : finiteSupport f v = f (v a) :=
    le_antisymm (Finset.sup'_le _ _ hm) (Finset.le_sup' (fun i ↦ f (v i)) ha)
  exact he.symm ▸ h a

lemma FrameOver.anchor_mem (h : FrameOver K B) {v : Label → Plane} (hv : ∀ a, InField K (v a)) :
    PairIn K (finiteAnchor B v) :=
  ⟨support_mem _ (fun a ↦ K.neg_mem (h.coordinates (hv a)).1),
   support_mem _ (fun a ↦ K.neg_mem (h.coordinates (hv a)).2)⟩

structure DataOver (K : Subfield ℝ) (D : Directions T) : Prop where
  first : FrameOver K D.basis
  second : FrameOver K D.secondBasis
  low : InField K D.origin
  high : InField K D.secondOrigin
  s : (D.s : ℝ) ∈ K
  rows : ∀ j, D.rowData j ∈ K

theorem DataOver.ratio (h : DataOver K D) : D.ratio ∈ K :=
  K.div_mem h.first.factor_mem (h.rows none)

theorem DataOver.points (h : DataOver K D) (a : Label) : InField K (D.points a) := by
  have ho : (D.other : ℝ) ∈ K := K.sub_mem K.one_mem h.s
  have h₁ := h.first.vertices_mem h.low K.one_mem a.1
  have h₂ := h.second.vertices_mem h.high K.one_mem a.2.1
  have h₃ := h.first.vertices_mem h.low h.s a.2.2.1
  have h₄ := h.second.vertices_mem h.high ho a.2.2.2
  exact (((h₁.smul (h.rows (some 0))).add (h₂.smul (h.rows (some 1)))).add
    ((h₃.add h₄).smul (h.rows (some 2)))).smul h.ratio

theorem DataOver.firstPoints (h : DataOver K D) (a : Label) : InField K (D.firstPoints a) :=
  (h.first.apply ((h.first.coordinates (h.points a)).add (h.first.anchor_mem h.points))).add h.low

theorem DataOver.secondPoints (h : DataOver K D) (a : Label) : InField K (D.secondPoints a) := by
  have hv := (h.second.coordinates (h.points a)).add (h.second.anchor_mem h.points)
  exact (h.first.apply (z := Directions.swapCoord _)
    ⟨K.sub_mem (K.sub_mem K.one_mem hv.1) hv.2, hv.2⟩).add h.low

theorem frame_data (hT : input T ≤ K) (i : ChartIndex) (z : Point)
    (hz : ∀ p, atPoint (input T).subtype z p ∈ K) : DataOver K (frameAt T i z) := by
  let D := frameAt T i z
  have hc (n : Fin 3) : InField K (vertices D.secondBasis D.secondOrigin 1 n) :=
    fun j ↦ (secondFormula T i (Formula.one _) n j).mem hz
  have h₀ : InField K D.secondOrigin := hc 0
  have h₁ : InField K (D.secondBasis (1, 0) + D.secondOrigin) := hc 1
  have h₂ : InField K (D.secondBasis (0, 1) + D.secondOrigin) := hc 2
  have hB : FrameOver K D.secondBasis := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using h₁.sub h₀
    · simpa using h₂.sub h₀
    · rw [← abs_pos, ← jac_eq]
      change 0 < factor D.secondBasis
      rw [D.factors.2]
      exact mul_pos (by norm_num) D.A_pos
  refine ⟨(edge_frame T i.1).mono hT, hB, (edge_input T i.1).1.mono hT, h₀,
    (heightFormula (input T)).mem hz, ?_⟩
  intro j
  rw [Directions.rowData_eq]
  exact (Faces.solutionFormula (gramFormula T i) (Faces.winner D.generators) j).mem hz

theorem trials_data {F : Type*} [Field F] [Algebra F ℝ] (hT : input T ≤ realClosure F)
    {c : Chart} (hc : c ∈ trials T) : DataOver (realClosure F) (directionsAt T c) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
  have h : ∀ a, (input T).subtype a ∈ realClosure F := fun a ↦ hT a.property
  exact frame_data hT i z (candidates_mem h hz).2.2.2

theorem input_le {F : Type*} [Field F] [Algebra F ℝ]
    (h : ∀ i j, IsAlgebraic F (T.points i j)) : input T ≤ realClosure F := by
  apply Subfield.closure_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact mem_realClosure.mpr (h i j)

end Exact

theorem coverage_ratio (T : Triangle) (c : Chart) :
    coverage (atChart T c) = 2 * (directionsAt T c).ratio := by
  rw [coverage_atChart, Directions.ratio_eq]
  exact mul_div_assoc _ _ _

/-- The conclusion holds over the input field and over any field over which
the vertices are algebraic, in particular over the rationals for algebraic inputs. -/
theorem algebraic_output (F : Type*) [Field F] [Algebra F ℝ] (T : Triangle)
    (h : ∀ i j, IsAlgebraic F (T.points i j)) :
    let D := directionsAt T (minimizingChart T)
    IsAlgebraic F (coverage (maximizingPair T)) ∧
    (∀ a j, IsAlgebraic F (D.firstPoints a j)) ∧ (∀ a j, IsAlgebraic F (D.secondPoints a j)) := by
  have hd := Exact.trials_data (Exact.input_le h) (minimizingChart_mem T)
  refine ⟨?_, fun a j ↦ mem_realClosure.mp (hd.firstPoints a j),
    fun a j ↦ mem_realClosure.mp (hd.secondPoints a j)⟩
  rw [maximizingPair, coverage_ratio, two_mul]
  exact mem_realClosure.mp ((realClosure F).add_mem hd.ratio hd.ratio)

/-- The two hulls are an optimal packing. The lists, and its coverage, have
coordinates algebraic over the six vertex coordinates. -/
theorem exact_solution (T : Triangle) :
    let D := directionsAt T (minimizingChart T)
    let p := maximizingPair T
    p.piece = convexHull ℝ (range D.firstPoints) ∧
    p.motion '' p.piece = convexHull ℝ (range D.secondPoints) ∧
    IsAlgebraic (Exact.input T) (coverage p) ∧
    (∀ a j, IsAlgebraic (Exact.input T) (D.firstPoints a j)) ∧
    (∀ a j, IsAlgebraic (Exact.input T) (D.secondPoints a j)) ∧
    ∀ q : Packing T, coverage q ≤ coverage p := by
  have halg (i j) : IsAlgebraic (Exact.input T) (T.points i j) :=
    isAlgebraic_algebraMap (⟨_, Exact.input_vertex T i j⟩ : Exact.input T)
  obtain ⟨hv, hx, hy⟩ := algebraic_output (Exact.input T) T halg
  have hout := (directionsAt T (minimizingChart T)).output_hulls
  exact ⟨hout.1, hout.2, hv, hx, hy, maximizingPair_optimal T⟩

end
end VibeMath.MixedArea

-- From VibeMath/Congruence.lean

/-!
# Congruence of subsets of the Euclidean plane

A distance-preserving bijection between the pieces is the restriction of
an ambient isometry, even for lower-dimensional or nonclosed pieces.
After centering at a point, the span of its graph preserves inner products
between the two projections. The resulting linear isometry on a subspace
extends to the plane.
-/

namespace VibeMath
open Set OMA.S_mo_352563
open scoped RealInnerProductSpace

private theorem graph_isometric (G : Set (Plane × Plane))
    (h : ∀ x ∈ G, ∀ y ∈ G, ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫)
    {x y : Plane × Plane} (hx : x ∈ Submodule.span ℝ G) (hy : y ∈ Submodule.span ℝ G) :
    ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫ := by
  refine Submodule.span_induction₂
    (p := fun x y _ _ ↦ ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · exact fun x y hx hy ↦ h x hx y hy
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ hx hy
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hx, hy]
  · intro x y z _ _ _ hy hz
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hy, hz]
  · intro r x y _ _ hx
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, hx]
  · intro r x y _ _ hy
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, hy]

private theorem extend_graph (G : Set (Plane × Plane))
    (h : ∀ x ∈ G, ∀ y ∈ G, ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫) :
    ∃ U : Plane ≃ₗᵢ[ℝ] Plane, ∀ z ∈ G, U z.1 = z.2 := by
  let R := Submodule.span ℝ G
  let f : R →ₗ[ℝ] Plane := (LinearMap.fst ℝ Plane Plane).comp R.subtype
  let g : R →ₗ[ℝ] Plane := (LinearMap.snd ℝ Plane Plane).comp R.subtype
  have eq (x : R) : ‖f x‖ = ‖g x‖ := by
    have he := graph_isometric G h x.property x.property
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hg : g x = 0 := norm_eq_zero.mp (by rw [← eq, hx, norm_zero])
    exact Subtype.ext (Prod.ext hx hg)
  let e := LinearEquiv.ofInjective f inj
  let L : f.range →ₗᵢ[ℝ] Plane := {
    toLinearMap := g.comp e.symm.toLinearMap
    norm_map' := by
      intro x
      change ‖g (e.symm x)‖ = ‖x‖
      rw [← eq]
      change ‖e (e.symm x)‖ = ‖x‖
      rw [e.apply_symm_apply] }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun z hz ↦ ?_⟩
  let x : R := ⟨z, Submodule.subset_span hz⟩
  change L.extend (e x : f.range).val = g x
  rw [L.extend_apply]
  change g (e.symm (e x)) = _
  rw [e.symm_apply_apply]

/-- Congruence as metric spaces suffices for congruence by a motion of the plane. -/
theorem extend_congruence {s t : Set Plane} (e : s ≃ᵢ t) :
    ∃ g : Plane ≃ᵢ Plane, g '' s = t := by
  by_cases hs : IsEmpty s
  · have ht : IsEmpty t := Function.isEmpty e.symm
    exact ⟨IsometryEquiv.refl _, by rw [Set.isEmpty_coe_sort.mp hs, Set.isEmpty_coe_sort.mp ht,
      image_empty]⟩
  obtain ⟨o⟩ := not_isEmpty_iff.mp hs
  let pair (x : s) : Plane × Plane := (x.val - o.val, (e x).val - (e o).val)
  have hd (x y : s) : ‖(e x).val - (e y).val‖ = ‖x.val - y.val‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact e.dist_eq x y
  have hip : ∀ x ∈ range pair, ∀ y ∈ range pair, ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫ := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp only [pair, real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, hd]
  obtain ⟨U, hU⟩ := extend_graph _ hip
  let g := ((IsometryEquiv.addRight (-o.val)).trans U.toIsometryEquiv).trans
    (IsometryEquiv.addRight (e o).val)
  have hg (x : s) : g x.val = (e x).val := by
    change U (x.val + -o.val) + (e o).val = _
    rw [← sub_eq_add_neg]
    exact (eq_sub_iff_add_eq.mp (hU (pair x) (mem_range_self x)))
  refine ⟨g, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).property
  · intro y hy
    let x := e.symm ⟨y, hy⟩
    exact ⟨x, x.property, (hg x).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩

end VibeMath

-- From VibeMath/Regions.lean

/-!
# Admissible regions with arbitrary boundaries

Replace each nonempty-interior convex set by its closure. This preserves
the two interiors and the area, so the fixed-triangle comparison also applies
when some boundary points are omitted.
-/

namespace VibeMath
open MeasureTheory Set OMA.S_mo_352563

/-- Closing an admissible convex region preserves the two-piece coverage. -/
theorem packing_of_closure {T : Triangle} {s : Set Plane} (g : Plane ≃ᵢ Plane)
    (hs : Convex ℝ s) (hi : (interior s).Nonempty)
    (inside : s ⊆ T.closedInterior) (mate_inside : g '' s ⊆ T.closedInterior)
    (separate : Disjoint (interior s) (interior (g '' s))) :
    ∃ p : Packing T, p.piece = closure s ∧ p.motion = g ∧
      coverage p = (volume (s ∪ g '' s)).toReal / (volume T.closedInterior).toReal := by
  have closed_inside := closure_minimal inside T.isCompact_closedInterior.isClosed
  have image_cl : g '' closure s = closure (g '' s) := g.toHomeomorph.image_closure s
  have same_int := hs.interior_closure_eq_interior_of_nonempty_interior hi
  have mate_int : interior (g '' closure s) = interior (g '' s) := by
    change interior (g.toHomeomorph '' closure s) = interior (g.toHomeomorph '' s)
    rw [← g.toHomeomorph.image_interior, same_int, g.toHomeomorph.image_interior]
  let p : Packing T := {
    piece := closure s
    motion := g
    compact_piece := T.isCompact_closedInterior.of_isClosed_subset isClosed_closure closed_inside
    convex_piece := hs.closure
    hasInterior := same_int.symm ▸ hi
    first_inside := closed_inside
    second_inside := image_cl ▸ closure_minimal mate_inside T.isCompact_closedInterior.isClosed
    separate := by rwa [same_int, mate_int] }
  refine ⟨p, rfl, rfl, ?_⟩
  have mate_conv : Convex ℝ (g '' s) :=
    hs.affine_image g.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap
  change (volume (closure s ∪ g '' closure s)).toReal / _ = _
  rw [image_cl, measure_congr ((closure_ae_eq_of_null_frontier (hs.addHaar_frontier volume)).union
    (closure_ae_eq_of_null_frontier (mate_conv.addHaar_frontier volume)))]

/-- A convex piece with empty interior and its congruent copy together have area zero. -/
theorem zero_area_of_empty_interior {s : Set Plane} (g : Plane ≃ᵢ Plane)
    (hs : Convex ℝ s) (hi : interior s = ∅) : volume (s ∪ g '' s) = 0 := by
  have null_of_empty {a : Set Plane} (hc : Convex ℝ a) (ha : interior a = ∅) : volume a = 0 := by
    rw [← measure_congr (interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)), ha,
      measure_empty]
  apply measure_union_null (null_of_empty hs hi)
  apply null_of_empty (hs.affine_image g.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap)
  change interior (g.toHomeomorph '' s) = ∅
  rw [← g.toHomeomorph.image_interior, hi, image_empty]

/-- Covers all convex sets, with no compactness or nonempty-interior hypothesis. -/
theorem arbitrary_pair_le {T : Triangle} {s : Set Plane} (g : Plane ≃ᵢ Plane)
    (hs : Convex ℝ s) (inside : s ⊆ T.closedInterior)
    (mate_inside : g '' s ⊆ T.closedInterior)
    (separate : Disjoint (interior s) (interior (g '' s))) :
    (volume (s ∪ g '' s)).toReal / (volume T.closedInterior).toReal ≤
      coverage (MixedArea.maximizingPair T) := by
  rcases (interior s).eq_empty_or_nonempty with hi|hi
  · rw [zero_area_of_empty_interior g hs hi, ENNReal.toReal_zero, zero_div]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · obtain ⟨p, _, _, he⟩ := packing_of_closure g hs hi inside mate_inside separate
    rw [← he]
    exact MixedArea.maximizingPair_optimal T p

/-- The two regions in the original question. Congruence here asks only for
a distance-preserving bijection between the sets themselves. -/
structure Admissible (T : Triangle) (s t : Set Plane) : Prop where
  convex_left : Convex ℝ s
  convex_right : Convex ℝ t
  inside_left : s ⊆ T.closedInterior
  inside_right : t ⊆ T.closedInterior
  congruent : Nonempty (s ≃ᵢ t)
  separate : Disjoint (interior s) (interior t)

theorem packing_admissible {T : Triangle} (p : Packing T) :
    Admissible T p.piece (p.motion '' p.piece) := by
  refine ⟨p.convex_piece, mate_convex p, p.first_inside, p.second_inside, ?_, p.separate⟩
  rw [image_eq_range]
  exact ⟨(p.motion.isometry.comp isometry_subtype_coe).isometryEquivOnRange⟩

theorem Admissible.area_union {T : Triangle} {s t : Set Plane} (h : Admissible T s t) :
    volume.real (s ∪ t) = volume.real s + volume.real t := by
  have hd : AEDisjoint volume s t := h.separate.aedisjoint.congr
    (interior_ae_eq_of_null_frontier (h.convex_left.addHaar_frontier volume)).symm
    (interior_ae_eq_of_null_frontier (h.convex_right.addHaar_frontier volume)).symm
  have hf := T.isCompact_closedInterior.measure_lt_top (μ := volume)
  exact measureReal_union₀ (h.convex_right.nullMeasurableSet volume) hd
    ((measure_mono h.inside_left).trans_lt hf).ne
    ((measure_mono h.inside_right).trans_lt hf).ne

/-- Absolute area comparison, with no boundary or dimension restrictions on competitors. -/
theorem Admissible.area_le {T : Triangle} {s t : Set Plane} (h : Admissible T s t) :
    let p := MixedArea.maximizingPair T
    volume.real s + volume.real t ≤ volume.real p.piece + volume.real (p.motion '' p.piece) := by
  obtain ⟨e⟩ := h.congruent
  obtain ⟨g, rfl⟩ := extend_congruence e
  dsimp only
  rw [← h.area_union, ← (packing_admissible (MixedArea.maximizingPair T)).area_union]
  exact (div_le_div_iff_of_pos_right (triangle_area_pos T)).mp
    (arbitrary_pair_le g h.convex_left h.inside_left h.inside_right h.separate)

open MixedArea in
/-- The two explicit lists give hulls that solve the area problem stated directly
for pairs of congruent convex regions. -/
theorem optimal_hulls (T : Triangle) :
    let D := directionsAt T (minimizingChart T)
    let A := convexHull ℝ (range D.firstPoints)
    let B := convexHull ℝ (range D.secondPoints)
    Admissible T A B ∧ (interior A).Nonempty ∧ (interior B).Nonempty ∧
      ∀ s t, Admissible T s t →
        volume.real s + volume.real t ≤ volume.real A + volume.real B := by
  let p := maximizingPair T
  have ho := (directionsAt T (minimizingChart T)).output_hulls
  dsimp only
  rw [← ho.1, ← ho.2]
  exact ⟨packing_admissible p, p.hasInterior, mate_interior p, fun _ _ h ↦ h.area_le⟩

end VibeMath

-- From VibeMath/Solution.lean

/-!
# The two conclusions of MathOverflow 352563

For every fixed triangle the displayed pair is optimal. Its coverage has a
sharp infimum over all triangles, and no triangle attains that infimum.
-/

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563 MixedArea

def bestCoverage (T : Triangle) := coverage (maximizingPair T)

theorem cutoff_lt_best (T : Triangle) : cutoff < bestCoverage T := by
  obtain ⟨q, hq⟩ := strict T
  exact hq.trans_le (maximizingPair_optimal T q)

open Filter Topology in
/-- Approaching the flat triangle at any positive heights tending to zero
forces the actual optimal values to converge to the sharp constant. -/
theorem best_coverage_limit {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hp : ∀ i, 0 < h i) (hz : Tendsto h l (𝓝 0)) :
    Tendsto (fun i ↦ bestCoverage (skinny (hp i))) l (𝓝 ((18 - 8 * Real.sqrt 2) / 7)) := by
  rw [← cutoff_value]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i ↦ (cutoff_lt_best (skinny (hp i))).le)
    (fun i ↦ thin_packing (hp i) (maximizingPair _))
  simpa using (((hz.const_mul 240).const_add 1).pow 2).const_mul cutoff

theorem best_infimum : IsGLB (range bestCoverage) cutoff := by
  constructor
  · rintro _ ⟨T, rfl⟩
    exact (cutoff_lt_best T).le
  · intro b hb
    by_contra! h
    obtain ⟨T, hT⟩ := thin ((b - cutoff) / 2) (by linarith)
    have hl : b ≤ bestCoverage T := hb (mem_range_self T)
    have hu : bestCoverage T ≤ cutoff + (b - cutoff) / 2 := hT (maximizingPair T)
    linarith

/-- The pair of finite hulls is optimal in every triangle. The optimal values
have the stated greatest lower bound, which is absent from their range. -/
theorem solution :
    (∀ T : Triangle,
      let D := directionsAt T (minimizingChart T)
      let p := maximizingPair T
      p.piece = convexHull ℝ (range D.firstPoints) ∧
      p.motion '' p.piece = convexHull ℝ (range D.secondPoints) ∧
      IsAlgebraic (Exact.input T) (coverage p) ∧
      (∀ a j, IsAlgebraic (Exact.input T) (D.firstPoints a j)) ∧
      (∀ a j, IsAlgebraic (Exact.input T) (D.secondPoints a j)) ∧
      (∀ q : Packing T, coverage q ≤ coverage p) ∧
      Admissible T p.piece (p.motion '' p.piece) ∧
      ∀ s t, Admissible T s t →
        volume.real s + volume.real t ≤ volume.real p.piece + volume.real (p.motion '' p.piece)) ∧
    IsGLB (range bestCoverage) ((18 - 8 * Real.sqrt 2) / 7) ∧
    (18 - 8 * Real.sqrt 2) / 7 ∉ range bestCoverage := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    obtain ⟨ha, hb, hv, hx, hy, hm⟩ := exact_solution T
    exact ⟨ha, hb, hv, hx, hy, hm, packing_admissible _, fun _ _ h ↦ h.area_le⟩
  · rw [← cutoff_value]
    exact best_infimum
  · rw [← cutoff_value]
    rintro ⟨T, hT⟩
    exact (cutoff_lt_best T).ne hT.symm

/-- The upstream conjunction fails precisely at the request for a worst triangle. -/
theorem disproof_of_solution :
    ¬ ∃ (best : (T : Triangle) → Packing T) (worst : Triangle),
      (∀ (T : Triangle) (p : Packing T), coverage p ≤ coverage (best T)) ∧
      (∀ T : Triangle, coverage (best worst) ≤ coverage (best T)) := by
  obtain ⟨hopt, hglb, hn⟩ := solution
  rintro ⟨best, worst, hb, hw⟩
  have hl : bestCoverage worst ∈ lowerBounds (range bestCoverage) := by
    rintro _ ⟨T, rfl⟩
    obtain ⟨_, _, _, _, _, hm, _⟩ := hopt T
    exact (hb worst _).trans ((hw T).trans (hm (best T)))
  exact hn ⟨worst, le_antisymm (hglb.2 hl) (hglb.1 (mem_range_self worst))⟩

end
end VibeMath

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352563.main) :=
  VibeMath.disproof_of_solution
