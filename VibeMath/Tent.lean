module

public import VibeMath.Sections
public import VibeMath.Reflection

/-!
Horizontal sections of the triangle and its reflected intersection.
-/

@[expose] public section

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
