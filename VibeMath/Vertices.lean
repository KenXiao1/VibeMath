module

public import VibeMath.Anchoring

/-!
# Evaluating the matrix at vertices

A triangle generator is the convex hull of three points, with repetitions at a
segment endpoint. Its support is a maximum of three numbers. Thus all entries
of the matrix use only the triangle coordinates, the two direction parameters,
arithmetic and comparisons.
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563 TriangleSum
open scoped NNReal Pointwise Matrix

def vertices (B : BasisMap) (o : Plane) (s : ℝ) : Fin 3 → Plane :=
  ![o, B (s, 0) + o, B (0, 1) + o]

theorem triangle_hull (B : BasisMap) (o : Plane) (s : ℝ≥0) :
    (triangleBody B o s : Set Plane) = convexHull ℝ (range (vertices B o s)) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hy', h⟩, rfl⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change y ≤ 1 at hy'
    change x + (s : ℝ) * y ≤ (s : ℝ) * 1 at h
    obtain ⟨u, hu, hu', hx'⟩ : ∃ u : ℝ, 0 ≤ u ∧ u + y ≤ 1 ∧ u * (s : ℝ) = x := by
      have h0 : (0 : ℝ) ≤ (s : ℝ) := s.property
      rcases h0.eq_or_lt with hs|hs
      · rw [← hs] at h ⊢
        exact ⟨0, le_rfl, by linarith, by linarith⟩
      · refine ⟨x / s, div_nonneg hx hs.le, ?_, div_mul_cancel₀ _ hs.ne'⟩
        rw [← le_sub_iff_add_le, div_le_iff₀ hs]
        linarith
    let w : Fin 3 → ℝ := ![1 - u - y, u, y]
    have hn : ∀ i ∈ Finset.univ, 0 ≤ w i := by
      intro i _
      fin_cases i <;> simp [w] <;> linarith
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hem := (convex_convexHull ℝ (range (vertices B o s))).sum_mem hn hw
      (fun i _ ↦ subset_convexHull ℝ _
        (show vertices B o s i ∈ range (vertices B o s) from ⟨i, rfl⟩))
    have e : ∑ i, w i • vertices B o s i = B (x, y) + o := by
      have he : u • ((s, 0) : XY) + y • ((0, 1) : XY) = (x, y) := by ext <;> simp [hx']
      rw [Fin.sum_univ_three]
      change (1 - u - y) • o + u • (B (s, 0) + o) + y • (B (0, 1) + o) = _
      rw [← he, map_add, map_smul, map_smul]
      module
    rwa [e] at hem
  · apply convexHull_min _ (triangleBody B o s).convex
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, ⟨by simp, by simp, by simp, by simp⟩, by simp [vertices]⟩
    · exact ⟨(s, 0), ⟨s.property, le_rfl, zero_le_one, by simp⟩, rfl⟩
    · exact ⟨(0, 1), ⟨le_rfl, zero_le_one, le_rfl, by simp⟩, rfl⟩

def vertexMax (f : Form) (v : Fin 3 → Plane) := max (f (v 0)) (max (f (v 1)) (f (v 2)))

theorem support_hull (f : Form) (P : Body) (v : Fin 3 → Plane)
    (h : (P : Set Plane) = convexHull ℝ (range v)) :
    support f P = vertexMax f v := by
  have hv (i : Fin 3) : v i ∈ P := by
    change v i ∈ (P : Set Plane)
    rw [h]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hsub : (P : Set Plane) ⊆ {x | f x ≤ vertexMax f v} := by
    rw [h]
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    rintro _ ⟨i, rfl⟩
    change f (v i) ≤ _
    fin_cases i <;> simp [vertexMax]
  obtain ⟨x, hx, he⟩ := (maximum_spec f P).1
  exact le_antisymm (he.symm.trans_le (hsub hx))
    (max_le (le_maximum _ (hv 0)) (max_le (le_maximum _ (hv 1)) (le_maximum _ (hv 2))))

theorem support_triangle (f : Form) (B : BasisMap) (o : Plane) (s : ℝ≥0) :
    support f (triangleBody B o s) = vertexMax f (vertices B o s) :=
  support_hull _ _ _ (triangle_hull _ _ _)

def vertexCost (B : BasisMap) (s : ℝ) (v : Fin 3 → Plane) :=
  vertexMax (roof B s) v + vertexMax (-xf B) v + s * vertexMax (-yf B) v

theorem cost_triangle (B : BasisMap) (s : ℝ) (E : BasisMap) (o : Plane) (t : ℝ≥0) :
    cost B s (triangleBody E o t) = vertexCost B s (vertices E o t) := by
  change support (roof B s) _ + support (-xf B) _ + s * support (-yf B) _ = _
  rw [support_triangle, support_triangle, support_triangle]
  rfl

theorem cost_cut (B : BasisMap) (o : Plane) {s : ℝ≥0} (hs : s ≤ 1) :
    cost B 1 (triangleBody B o s) = 1 := by
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  rw [cost_triangle]
  simp [vertexCost, vertexMax, vertices, roof, xf, yf]
  grind

/-- The four independent mixed terms correspond to the pairs
`(T,RT)`, `(T,RV)`, `(U,RT)`, and `(U,RV)`. -/
def matrixOf (C a b d e : ℝ) : Gram :=
  !![C, a, C + b; a, C, C + d; C + b, C + d, C + 2 * e]

def fromVertices (B : BasisMap) (C s : ℝ) (rt rv : Fin 3 → Plane) : Gram :=
  matrixOf C (C * vertexCost B 1 rt) (C * vertexCost B 1 rv)
    (C * vertexCost B s rt) (C * vertexCost B s rv)

namespace Directions
variable {T : Triangle} (D : Directions T)

def vertexMatrix : Gram :=
  fromVertices D.basis (2 * D.A) D.s (vertices D.secondBasis D.secondOrigin 1)
    (vertices D.secondBasis D.secondOrigin D.other)

theorem gram_vertex : gram D.generators = D.vertexMatrix := by
  let F := triangleGenerator D.basis D.origin 1
  let R := triangleGenerator D.secondBasis D.secondOrigin 1
  let U := triangleGenerator D.basis D.origin D.s
  let V := triangleGenerator D.secondBasis D.secondOrigin D.other
  let C := 2 * D.A
  have hf (s : ℝ≥0) : 2 * area (triangleGenerator D.basis D.origin s).shape = C * s := by
    change 2 * area (triangleBody D.basis D.origin s) = _
    rw [triangle_area, D.factors.1]
    dsimp [C]
    ring
  have hr (s : ℝ≥0) :
      2 * area (triangleGenerator D.secondBasis D.secondOrigin s).shape = C * s := by
    change 2 * area (triangleBody D.secondBasis D.secondOrigin s) = _
    rw [triangle_area, D.factors.2]
    dsimp [C]
    ring
  have hff : F.coeff F.shape = C := by
    rw [coeff_self, hf]
    simp
  have hrr : R.coeff R.shape = C := by
    rw [coeff_self, hr]
    simp
  have hfu : F.coeff U.shape = C := by
    change factor D.basis * cost D.basis 1 (triangleBody D.basis D.origin D.s) = C
    rw [cost_cut _ _ D.s_le, mul_one, D.factors.1]
  have hrv : R.coeff V.shape = C := by
    have ho : D.other ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      change 1 - (D.s : ℝ) ≤ 1
      exact sub_le_self _ D.s.property
    change factor D.secondBasis *
      cost D.secondBasis 1 (triangleBody D.secondBasis D.secondOrigin D.other) = C
    rw [cost_cut _ _ ho, mul_one, D.factors.2]
  have hfw : F.coeff (joined U V).shape = C + F.coeff V.shape := by
    change F.coeff (U.shape + V.shape) = _
    rw [map_add, hfu]
  have hrw : R.coeff (joined U V).shape = C + U.coeff R.shape := by
    change R.coeff (U.shape + V.shape) = _
    rw [map_add, hrv, coeff_symm R U, add_comm]
  have hww : (joined U V).coeff (joined U V).shape = C + 2 * U.coeff V.shape := by
    rw [coeff_self]
    change 2 * area (U.shape + V.shape) = _
    rw [area_add U.shape V, coeff_symm V U]
    have hu : 2 * area U.shape = C * D.s := hf D.s
    have hv : 2 * area V.shape = C * (1 - (D.s : ℝ)) := hr D.other
    linarith
  have hgram : gram D.generators =
      matrixOf C (F.coeff R.shape) (F.coeff V.shape) (U.coeff R.shape) (U.coeff V.shape) := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hff
    · rfl
    · exact hfw
    · exact coeff_symm R F
    · exact hrr
    · exact hrw
    · exact (coeff_symm (joined U V) F).trans hfw
    · exact (coeff_symm (joined U V) R).trans hrw
    · exact hww
  have hcross (s t : ℝ≥0) :
      (triangleGenerator D.basis D.origin s).coeff
        (triangleGenerator D.secondBasis D.secondOrigin t).shape =
      C * vertexCost D.basis s (vertices D.secondBasis D.secondOrigin t) := by
    change factor D.basis * cost D.basis s (triangleBody D.secondBasis D.secondOrigin t) = _
    rw [D.factors.1, cost_triangle]
  rw [hgram]
  dsimp only [F, R, U, V, vertexMatrix, fromVertices]
  rw [hcross, hcross, hcross, hcross]
  rfl

/-- Finite generators for the polygon before scaling. The set has at most `3^4` points. -/
def sums (w : Fin 3 → ℝ≥0) : Set Plane :=
  (w 0 : ℝ) • range (vertices D.basis D.origin 1) +
  (w 1 : ℝ) • range (vertices D.secondBasis D.secondOrigin 1) +
  (w 2 : ℝ) • (range (vertices D.basis D.origin D.s) +
    range (vertices D.secondBasis D.secondOrigin D.other))

theorem sums_finite (w : Fin 3 → ℝ≥0) : (D.sums w).Finite :=
  (((finite_range _).smul_set).add ((finite_range _).smul_set)).add
    (((finite_range _).add (finite_range _)).smul_set)

theorem W_hull (w : Fin 3 → ℝ≥0) : (D.W w : Set Plane) = convexHull ℝ (D.sums w) := by
  change (w 0 : ℝ) • (triangleBody D.basis D.origin 1 : Set Plane) +
    (w 1 : ℝ) • (triangleBody D.secondBasis D.secondOrigin 1 : Set Plane) +
    (w 2 : ℝ) • ((triangleBody D.basis D.origin D.s : Set Plane) +
      (triangleBody D.secondBasis D.secondOrigin D.other : Set Plane)) = _
  simp only [sums, convexHull_add, convexHull_smul, triangle_hull, NNReal.coe_one]

/-- The actual output pieces are convex hulls of finite point sets. -/
theorem construct_hulls {w : Fin 3 → ℝ≥0} (hw : D.Maximizes w) :
    let p := D.construct w hw
    let S := (D.scale w : ℝ) • D.sums w
    p.piece = convexHull ℝ (D.first (D.candidate w) '' S) ∧
      p.motion '' p.piece = convexHull ℝ (D.second (D.candidate w) '' S) := by
  intro p S
  have he (g : Plane ≃ᵢ Plane) :
      g '' (D.candidate w : Set Plane) = convexHull ℝ (g '' S) := by
    change g '' ((D.scale w : ℝ) • (D.W w : Set Plane)) = _
    rw [D.W_hull, ← convexHull_smul]
    exact g.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap.image_convexHull S
  refine ⟨he _, ?_⟩
  change D.transport _ '' (D.first _ '' (D.candidate w : Set Plane)) = _
  rw [D.transport_image]
  exact he _

end Directions
end
end VibeMath.MixedArea
