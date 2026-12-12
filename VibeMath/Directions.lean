module

public import VibeMath.TriangleGenerator
public import VibeMath.Construct

/-!
# Anchoring the two pieces for fixed directions

The coordinate triangles use opposite endpoints of the same edge as origins.
The unit triangle and its coordinates are valid also when the separator is
parallel to an edge. Translations of the two copies are independent.
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563 TriangleSum
open scoped NNReal Pointwise

structure Directions (T : Triangle) where
  origin : Plane
  basis : BasisMap
  orthogonalPart : Plane ≃ₗᵢ[ℝ] Plane
  s : ℝ≥0
  s_le : s ≤ 1
  triangle : T.closedInterior = (triangleBody basis origin 1 : Set Plane)

def flip : XY ≃L[ℝ] XY := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun z ↦ (-z.1 - z.2, z.2)
    invFun := fun z ↦ (-z.1 - z.2, z.2)
    left_inv := by rintro ⟨x, y⟩; simp
    right_inv := by rintro ⟨x, y⟩; simp
    map_add' := by rintro ⟨x, y⟩ ⟨u, v⟩; ext <;> simp; ring
    map_smul' := by rintro a ⟨x, y⟩; ext <;> simp; ring }

namespace Directions
variable {T : Triangle} (D : Directions T)

/-- The inverse orthogonal map is applied before forming the second body's Minkowski sums. -/
def secondBasis : BasisMap :=
  (flip.trans D.basis).trans D.orthogonalPart.symm.toContinuousLinearEquiv
def endpoint := D.basis (1, 0) + D.origin
def secondOrigin := D.orthogonalPart.symm D.endpoint
def other : ℝ≥0 := ⟨1 - (D.s : ℝ), sub_nonneg.mpr (by exact_mod_cast D.s_le)⟩

def height (s : ℝ) (z : XY) := z.1 + s * z.2
def level (x : Plane) := roof D.basis D.s (x - D.origin)

def swapCoord (z : XY) : XY := (1 - z.1 - z.2, z.2)

lemma swap_twice (z : XY) : swapCoord (swapCoord z) = z := by ext <;> simp [swapCoord]; ring

lemma swap_inside (z : XY) : swapCoord z ∈ rightTri 1 1 ↔ z ∈ rightTri 1 1 := by
  simp [rightTri, swapCoord]
  grind

lemma first_inside (z : XY) : D.basis z + D.origin ∈ T.closedInterior ↔ z ∈ rightTri 1 1 := by
  rw [D.triangle]
  change _ ∈ (fun z ↦ D.basis z + D.origin) '' rightTri 1 1 ↔ _
  constructor
  · rintro ⟨w, hw, ew⟩
    exact D.basis.injective (add_right_cancel ew) ▸ hw
  · exact fun hz ↦ ⟨z, hz, rfl⟩

lemma second_world (z : XY) : D.orthogonalPart (D.secondBasis z + D.secondOrigin) =
    D.basis (swapCoord z) + D.origin := by
  have he : flip z + (1, 0) = swapCoord z := by
    ext <;> simp [flip, swapCoord]; ring
  calc
    _ = D.basis (flip z) + (D.basis (1, 0) + D.origin) := by
      simp [secondBasis, secondOrigin, endpoint]
    _ = _ := by rw [← add_assoc, ← map_add, he]

lemma second_inside (z : XY) :
    D.orthogonalPart (D.secondBasis z + D.secondOrigin) ∈ T.closedInterior ↔
    z ∈ rightTri 1 1 := by rw [D.second_world, D.first_inside, swap_inside]

lemma first_level (z : XY) : D.level (D.basis z + D.origin) = height D.s z := by
  unfold level
  rw [add_sub_cancel_right]
  change height D.s (D.basis.symm (D.basis z)) = _
  rw [D.basis.symm_apply_apply]

lemma second_level (z : XY) :
    D.level (D.orthogonalPart (D.secondBasis z + D.secondOrigin)) = 1 - height D.other z := by
  rw [D.second_world, D.first_level]
  change (1 - z.1 - z.2) + (D.s : ℝ) * z.2 = 1 - (z.1 + (1 - (D.s : ℝ)) * z.2)
  ring

lemma second_triangle :
    D.orthogonalPart '' (triangleBody D.secondBasis D.secondOrigin 1 : Set Plane)
    = T.closedInterior := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (D.second_inside z).2 hz
  · intro hx
    let z := D.secondBasis.symm (D.orthogonalPart.symm x - D.secondOrigin)
    have ez : D.secondBasis z + D.secondOrigin = D.orthogonalPart.symm x := by simp [z]
    refine ⟨D.orthogonalPart.symm x, ⟨z, ?_, ez⟩, D.orthogonalPart.apply_symm_apply x⟩
    apply (D.second_inside z).1
    simpa [ez] using hx

def A (_ : Directions T) := volume.real T.closedInterior
theorem A_pos : 0 < D.A := triangle_area_pos T

theorem factors : factor D.basis = 2 * D.A ∧ factor D.secondBasis = 2 * D.A := by
  have h₁ : area (triangleBody D.basis D.origin 1) = D.A := congrArg volume.real D.triangle.symm
  have h₂ : area (triangleBody D.secondBasis D.secondOrigin 1) = D.A := by
    have h := motion_area D.orthogonalPart.toIsometryEquiv
      (triangleBody D.secondBasis D.secondOrigin 1 : Set Plane)
    change volume.real (D.orthogonalPart '' _) = _ at h
    rwa [D.second_triangle, eq_comm] at h
  rw [triangle_area] at h₁ h₂
  norm_num at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- The three polygons are the triangle, its image under the inverse map, and the sum of the two
auxiliary triangles cut through the third vertex. -/
def generators : Fin 3 → Generator := ![
  triangleGenerator D.basis D.origin 1,
  triangleGenerator D.secondBasis D.secondOrigin 1,
  joined (triangleGenerator D.basis D.origin D.s)
    (triangleGenerator D.secondBasis D.secondOrigin D.other)]

theorem costs (P : Body) :
    (∀ i, (D.generators i).coeff P ≤ 2 * D.A) ↔
      cost D.basis 1 P ≤ 1 ∧ cost D.secondBasis 1 P ≤ 1 ∧
      cost D.basis D.s P + cost D.secondBasis D.other P ≤ 1 := by
  have ha : 0 < 2 * D.A := by have := D.A_pos; positivity
  have eqn {a : ℝ} : 2 * D.A * a ≤ 2 * D.A ↔ a ≤ 1 := by
    simpa using (mul_le_mul_iff_right₀ ha (b := a) (c := 1))
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  change (factor D.basis * cost D.basis 1 P ≤ _ ∧
    factor D.secondBasis * cost D.secondBasis 1 P ≤ _ ∧
    factor D.basis * cost D.basis D.s P +
    factor D.secondBasis * cost D.secondBasis D.other P ≤ _) ↔ _
  rw [D.factors.1, D.factors.2, ← mul_add, eqn, eqn, eqn]

end Directions

open Directions

/-- Translate a piece in triangle coordinates and impose a support bound on its separator height. -/
def placed (B : BasisMap) (s : ℝ) (P : Body) (u : XY) (k : ℝ) :=
  ∀ p ∈ P, B.symm p + u ∈ rightTri 1 1 ∧ height s (B.symm p + u) ≤ k

def anchor (B : BasisMap) (P : Body) : XY := (-xmin B P, -ymin B P)

theorem anchor_placed (B : BasisMap) (s : ℝ) (P : Body) (h : cost B 1 P ≤ 1) :
    placed B s P (anchor B P) (cost B s P) := by
  intro p hp
  have h₁ := (frame_supports B 1 P).bounds _ (mem_image_of_mem B.symm hp)
  have h₂ := (frame_supports B s P).bounds _ (mem_image_of_mem B.symm hp)
  rw [cost_value] at h ⊢
  change (0 ≤ (B.symm p).1 + -xmin B P ∧ 0 ≤ (B.symm p).2 + -ymin B P ∧
    (B.symm p).2 + -ymin B P ≤ 1 ∧
    (B.symm p).1 + -xmin B P + 1 * ((B.symm p).2 + -ymin B P) ≤ 1 * 1) ∧
    ((B.symm p).1 + -xmin B P) + s * ((B.symm p).2 + -ymin B P) ≤ _
  obtain ⟨hx, hy, hr⟩ := h₁
  constructor
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · linarith [h₂.2.2]

private theorem cost_le {B : BasisMap} {s : ℝ} (hs : 0 ≤ s) {P : Body} {u : XY} {k : ℝ}
    (h : ∀ p ∈ P, 0 ≤ (B.symm p + u).1 ∧ 0 ≤ (B.symm p + u).2 ∧ height s (B.symm p + u) ≤ k) :
    cost B s P ≤ k := by
  obtain ⟨_, ⟨p, hp, rfl⟩, ex⟩ := (frame_supports B s P).left
  obtain ⟨_, ⟨q, hq, rfl⟩, ey⟩ := (frame_supports B s P).bottom
  obtain ⟨_, ⟨r, hr, rfl⟩, ez⟩ := (frame_supports B s P).roof
  have hx := (h p hp).1
  have hy := (h q hq).2.1
  have hz := (h r hr).2.2
  simp only [height, Prod.fst_add, Prod.snd_add] at hx hy hz
  rw [ex] at hx
  rw [ey] at hy
  rw [cost_value]
  nlinarith only [hx, mul_nonneg hs hy, hz, ez]

theorem placed_costs {B : BasisMap} {s : ℝ} (hs : 0 ≤ s) {P : Body} {u : XY} {k : ℝ}
    (h : placed B s P u k) : cost B 1 P ≤ 1 ∧ cost B s P ≤ k := by
  constructor
  · apply cost_le (u := u) zero_le_one
    intro p hp
    obtain ⟨hx, hy, _, hh⟩ := (h p hp).1
    exact ⟨hx, hy, by simpa [height] using hh⟩
  · apply cost_le (u := u) hs
    intro p hp
    obtain ⟨hm, hk⟩ := h p hp
    exact ⟨hm.1, hm.2.1, hk⟩

end
end VibeMath.MixedArea
