module

public import VibeMath.CoordinateTests

/-!
# Exact sign tests for a direction chart

The second triangle and its subtriangle are obtained by applying the rational
orthogonal map to the three original vertices, with the second vertex of the
subtriangle replaced by the point at separator height `s` on the base.
-/

@[expose] public section
namespace VibeMath.MixedArea.Exact
noncomputable section
open Set OMA.S_mo_352563 VibeMath.Algebraic
open scoped NNReal Matrix

def chart (i : ChartIndex) (z : Point) : Chart := (i, z.q, height z.u)

theorem chart_surjective (c : Chart) (v : ℝ) :
    ∃ z : Point, z.v = v ∧ chart c.1 z = c := by
  rcases c with ⟨i, q, s⟩
  let u : window := ⟨2 * s.val - 1, by constructor <;> linarith [s.property.1, s.property.2]⟩
  have hs : height u = s := Subtype.ext (by change (2 * s.val - 1 + 1) / 2 = s.val; ring)
  exact ⟨⟨v, q, u⟩, rfl, by simp [chart, hs]⟩

variable {T : Triangle}

def corners (e : Edge T) (t : ℝ) : Fin 3 → Plane := ![e.j, t • (e.i - e.j) + e.j, e.k]

theorem second_corners (e : Edge T) (Q : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ≥0) (hs : s ≤ 1)
    (t : ℝ) :
    vertices (e.directions Q s hs).secondBasis (e.directions Q s hs).secondOrigin t =
      fun i ↦ Q.symm (corners e t i) := by
  funext i
  fin_cases i <;>
    simp [vertices, Edge.directions, Directions.secondBasis, Directions.secondOrigin,
      Directions.endpoint, flip, corners, Edge.basis_apply, map_sub]
  module

variable (T : Triangle) (i : ChartIndex)

def frameAt (z : Point) := directionsAt T (chart i z)

def cornerFormula {t : Point → ℝ} (ht : Scalar (input T) t) (m : Fin 3) :
    Vector (input T) (fun z ↦ corners (cyclic T i.1) (t z) m) := by
  have hi := (edge_input T i.1).1
  have hj := (edge_input T i.1).2.1
  have hk := (edge_input T i.1).2.2
  by_cases h₀ : m = 0
  · subst m
    exact vector hj
  by_cases h₁ : m = 1
  · subst m
    exact fun n ↦ (ht.mul (scalar ((hi.sub hj) n))).add (scalar (hj n))
  have h₂ : m = 2 := by omega
  subst m
  exact vector hk

def secondFormula {t : Point → ℝ} (ht : Scalar (input T) t) (m : Fin 3) :
    Vector (input T) (fun z ↦ vertices (frameAt T i z).secondBasis
      (frameAt T i z).secondOrigin (t z) m) :=
  fun n ↦ (orthoFormula (cornerFormula T i ht m) i.2.1 i.2.2 n).congr fun z ↦ by
    dsimp only [frameAt, directionsAt, chart]
    erw [second_corners]
    rfl

def matrixFormula {K : Subfield ℝ} {C a b d e : Point → ℝ}
    (hC : Scalar K C) (ha : Scalar K a) (hb : Scalar K b) (hd : Scalar K d) (he : Scalar K e)
    (m n : Fin 3) : Scalar K (fun z ↦ matrixOf (C z) (a z) (b z) (d z) (e z) m n) := by
  match m, n with
  | 0, 0 => exact hC
  | 0, 1 => exact ha
  | 0, 2 => exact hC.add hb
  | 1, 0 => exact ha
  | 1, 1 => exact hC
  | 1, 2 => exact hC.add hd
  | 2, 0 => exact hC.add hb
  | 2, 1 => exact hC.add hd
  | 2, 2 => exact hC.add ((Formula.two _).mul he)

def gramFormula (m n : Fin 3) :
    Scalar (input T) (fun z ↦ gram (frameAt T i z).generators m n) := by
  let s := heightFormula (input T)
  let t := (Formula.one _).sub s
  let rt := secondFormula T i (Formula.one _)
  let rv := secondFormula T i t
  let h := edge_frame T i.1
  let C := scalar h.factor_mem
  let a := C.mul (costFormula h rt (Formula.one _))
  let b := C.mul (costFormula h rv (Formula.one _))
  let d := C.mul (costFormula h rt s)
  let e := C.mul (costFormula h rv s)
  apply (matrixFormula C a b d e m n).congr
  intro z
  rw [Directions.gram_vertex, Directions.vertexMatrix, fromVertices,
    ← (frameAt T i z).factors.1]
  rfl

/-- The two-dimensional decision problem, with the value as the base variable. -/
def Below (z : Point) : Prop :=
  let D := gram (frameAt T i z).generators
  ∀ I ∈ Faces.faces, Faces.Retained D I → Faces.score D I ≤ z.v

def decideBelow : Decision (R := Tower (input T)) (atPoint (input T).subtype) (Below T i) :=
  Faces.testBound (gramFormula T i) (valFormula (input T))

end
end VibeMath.MixedArea.Exact
