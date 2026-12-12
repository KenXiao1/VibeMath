module

public import VibeMath.Directions
public import VibeMath.WeightSolver

/-!
# Placing the optimal body for two prescribed directions

The weight maximum determines the scale. The two coordinate minima determine the translations.
The resulting isometry sends the first anchored body to the second one, with the prescribed
orthogonal part. The value theorem compares it with all bodies fitting those directions.
-/

@[expose] public section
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
