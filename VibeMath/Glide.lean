module

public import VibeMath.Polygon

/-!
# The angle-bisector glide (Section 2.2)

In oblique coordinates along the two sides at a vertex, scaled to equal length, the
triangle is `u, v ≥ 0, u + v / r ≤ 1`. The pentagon below and its image under
`(u, v) ↦ (v, u + 2k)` are separated by `v - u = k` and cover `4 / (3 + r)` of the triangle.
-/

@[expose] public section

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
