module

public import VibeMath.TriangleSum

/-!
# The mixed-area coefficient of a triangle, including a segment

In a triangle frame the three support values of `C` are its least coordinates and
the maximum of `x+s*y`. The triangle with vertices `(0,0), (s,0), (0,1)`
has twice its mixed area with `C` equal to `top - xmin - s*ymin`.
-/

@[expose] public section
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
