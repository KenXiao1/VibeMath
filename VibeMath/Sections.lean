module

public import VibeMath.Packing
public import VibeMath.Fibers

/-!
Fubini's theorem for compact pieces in product coordinates.
-/

@[expose] public section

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
