module

public import VibeMath.SeparatorCharts

/-!
# Rational charts for the orthogonal group

The columns are `(a,c)` and `δ(-c,a)`, where `(a,c) = σ(1-q²,2q)/(1+q²)`.
The sign `σ` selects the semicircle and `δ` the orientation. Both endpoints of the
parameter interval are allowed.
-/

@[expose] public section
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
