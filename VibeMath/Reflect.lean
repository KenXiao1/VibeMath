module

public import VibeMath.Rotate

/-!
# The perpendicular reflection (Section 2.1)

In coordinates along the longest side and the altitude, the triangle is the tent
`0 ≤ y ≤ 1, t y ≤ x ≤ 1 - (1 - t) y` with `0 ≤ t ≤ 1 / 2`. With `c = 2 / (3 - 2 t)` the
quadrilateral `y ≥ 0, x ≥ t y, x ≥ c - 1 + (1 - t) y, x ≤ c / 2` has area `c / 4`, and it and
its mirror image in the line `x = c / 2` lie in the triangle. Together they cover the
fraction `c` of it.
-/

@[expose] public section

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
