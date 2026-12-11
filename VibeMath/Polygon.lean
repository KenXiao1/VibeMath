module

public import VibeMath.Construct

/-!
# Polygons in coordinates

Closed half-planes, relabelled frames, frame distances, and areas of polygons whose
horizontal sections are intervals with affine endpoints on consecutive height ranges.
-/

@[expose] public section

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
