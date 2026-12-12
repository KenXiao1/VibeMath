module

public import VibeMath.Optimal

/-!
# Finite coordinates for the returned pair

One label selects one corner of each of the four component triangles.
Their weighted sums give at most 81 generating points. Maximizing the two
negative coordinate forms on this list gives each anchoring translation.
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open Set OMA.S_mo_352563
open scoped NNReal Pointwise

abbrev Label := Fin 3 × Fin 3 × Fin 3 × Fin 3

def finiteSupport (f : Form) (v : Label → Plane) :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ f (v i)

theorem finiteSupport_eq (f : Form) (P : Body) (v : Label → Plane)
    (he : (P : Set Plane) = convexHull ℝ (range v)) :
    finiteSupport f v = maximum f P := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ ?_
    intro i _
    apply le_maximum
    change v i ∈ (P : Set Plane)
    rw [he]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  · obtain ⟨x, hx, hx'⟩ := (maximum_spec f P).1
    have h : (P : Set Plane) ⊆ {x | f x ≤ finiteSupport f v} := by
      rw [he]
      apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
      rintro _ ⟨i, rfl⟩
      exact Finset.le_sup' (fun j ↦ f (v j)) (Finset.mem_univ i)
    exact hx'.symm.trans_le (h hx)

def finiteAnchor (B : BasisMap) (v : Label → Plane) : XY :=
  (finiteSupport (-xf B) v, finiteSupport (-yf B) v)

theorem finiteAnchor_eq (B : BasisMap) (P : Body) (v : Label → Plane)
    (he : (P : Set Plane) = convexHull ℝ (range v)) :
    finiteAnchor B v = anchor B P := by
  simp [finiteAnchor, finiteSupport_eq _ P v he, anchor, xmin, ymin]

namespace Directions
variable {T : Triangle} (D : Directions T)

def winningFace (M : Gram) (h : (Faces.retained M).Nonempty) :=
  (Finset.exists_max_image _ (Faces.score M) h).choose

theorem faces_nonempty : (Faces.retained D.vertexMatrix).Nonempty := by
  rw [← D.gram_vertex]
  exact Faces.retained_nonempty _

/-- Solve the winning system using the matrix of vertex values. -/
def rowData : Faces.Vector :=
  Faces.solution D.vertexMatrix (winningFace D.vertexMatrix D.faces_nonempty)

theorem rowData_eq :
    D.rowData = Faces.solution (gram D.generators) (Faces.winner D.generators) := by
  unfold rowData
  generalize_proofs h
  revert h
  rw [← D.gram_vertex]
  intro h
  rfl

theorem rowData_spec :
    Faces.coords D.rowData = realWeights D.weights ∧
    D.rowData none = 2 * area (D.W D.weights) := by
  rw [D.rowData_eq]
  have hr := (Finset.mem_filter.mp (Faces.winner_spec D.generators).1).2
  exact ⟨funext (fun i ↦ (Real.coe_toNNReal _ (hr.2 i)).symm),
    (Faces.retained_spec hr).2.symm⟩

def ratio := factor D.basis / D.rowData none

theorem ratio_eq : D.ratio = (D.scale D.weights : ℝ) := by
  rw [ratio, D.factors.1, D.rowData_spec.2]
  change 2 * D.A / (2 * area (D.W D.weights)) = D.A / area (D.W D.weights)
  exact mul_div_mul_left _ _ (by norm_num)

def combinations (w : Fin 3 → ℝ) (a : Label) :=
  w 0 • vertices D.basis D.origin 1 a.1 +
  w 1 • vertices D.secondBasis D.secondOrigin 1 a.2.1 +
  w 2 • (vertices D.basis D.origin D.s a.2.2.1 +
    vertices D.secondBasis D.secondOrigin D.other a.2.2.2)

theorem combinations_range (w : Fin 3 → ℝ≥0) :
    range (D.combinations (realWeights w)) = D.sums w := by
  ext x
  constructor
  · rintro ⟨⟨a, b, c, d⟩, rfl⟩
    exact add_mem_add (add_mem_add (smul_mem_smul_set ⟨a, rfl⟩)
        (smul_mem_smul_set ⟨b, rfl⟩))
      (smul_mem_smul_set (add_mem_add ⟨c, rfl⟩ ⟨d, rfl⟩))
  · rintro ⟨_, ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, _, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩,
      _, ⟨_, ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(a, b, c, d), rfl⟩

def points (a : Label) := D.ratio • D.combinations (Faces.coords D.rowData) a

theorem points_hull :
    (D.candidate D.weights : Set Plane) = convexHull ℝ (range D.points) := by
  have hr : range D.points = D.ratio • range (D.combinations (Faces.coords D.rowData)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  rw [hr, D.ratio_eq, D.rowData_spec.1, D.combinations_range, convexHull_smul, ← D.W_hull]
  rfl

def firstPoints (a : Label) :=
  D.basis (D.basis.symm (D.points a) + finiteAnchor D.basis D.points) + D.origin

def secondPoints (a : Label) :=
  D.basis (swapCoord (D.secondBasis.symm (D.points a) + finiteAnchor D.secondBasis D.points)) +
    D.origin

/-- The hulls of the two coordinate lists are exactly the members of the constructed pair. -/
theorem output_hulls :
    let p := D.construct D.weights D.weights_max
    p.piece = convexHull ℝ (range D.firstPoints) ∧
    p.motion '' p.piece = convexHull ℝ (range D.secondPoints) := by
  let P := D.candidate D.weights
  have he (g : Plane ≃ᵢ Plane) :
      g '' (P : Set Plane) = convexHull ℝ (range (g ∘ D.points)) := by
    rw [range_comp, show (P : Set Plane) = _ from D.points_hull]
    exact g.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap.image_convexHull _
  have h₁ : D.first P ∘ D.points = D.firstPoints := by
    funext a
    rw [Function.comp_apply, first, shift_apply, firstPoints, finiteAnchor_eq _ _ _ D.points_hull]
  have h₂ : D.second P ∘ D.points = D.secondPoints := by
    funext a
    change D.orthogonalPart (shift _ _ _ (D.points a)) = _
    rw [shift_apply, D.second_world, secondPoints, finiteAnchor_eq _ _ _ D.points_hull]
  change D.first P '' (P : Set Plane) = _ ∧ D.transport P '' (D.first P '' (P : Set Plane)) = _
  rw [D.transport_image, he, he, h₁, h₂]
  exact ⟨rfl, rfl⟩

end Directions
end
end VibeMath.MixedArea
