module

public import VibeMath.Glide

/-!
# The half-angle rotation (Section 2.3)

At a vertex with sides `1` and `b ≤ 1` and angle `θ`, take coordinates along the longer side
and along the bisector, both of the longer side's length. With `D = 2 cos (θ / 2)` the triangle
is `D x + y ≥ 0, y ≥ 0, x + p y ≤ 1` where `p = (1 + b) / (D b)`, and the rotation about the
vertex by `θ / 2` composed with a translation, `(x, y) ↦ (k - y, x + D y - (1 + D) k)`, carries the
pentagon below to a copy on the other side of the line `x = k`.
-/

@[expose] public section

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
