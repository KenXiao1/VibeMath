module

public import VibeMath.Tent

/-!
Enlargement and renormalization for the finite - altitude estimate.
-/

@[expose] public section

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
