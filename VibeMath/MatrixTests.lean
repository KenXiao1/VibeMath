module

public import VibeMath.Algebraic.Formula
public import VibeMath.WeightSolver

/-!
# Polynomial tests for the stationary systems

The determinant and Cramer numerators are polynomial expressions. The bound
test is an implication for every nonempty face, so singular faces contribute
no constraints and ties are preserved.
-/

@[expose] public section
noncomputable section
namespace VibeMath.Algebraic.Formula
variable {R Z ι : Type*} [CommRing R] {ρ : Z → R →+* ℝ} [Fintype ι] [DecidableEq ι]
  {M : Z → Matrix ι ι ℝ}

def determinant (h : ∀ i j, Formula ρ (fun z ↦ M z i j)) :
    Formula ρ (fun z ↦ (M z).det) := by
  let H (σ : Equiv.Perm ι) := (int ρ (Equiv.Perm.sign σ : ℤ)).mul
    (prod (fun i ↦ h (σ i) i))
  exact (sum H).congr (fun z ↦ (Matrix.det_apply' _).symm)

def cofactor (h : ∀ i j, Formula ρ (fun z ↦ M z i j)) (i j : ι) :
    Formula ρ (fun z ↦ (M z).adjugate i j) := by
  let N (z : Z) := (M z).updateRow j (Pi.single i 1)
  have hN (a b) : Formula ρ (fun z ↦ N z a b) := by
    by_cases ha : a = j
    · by_cases hb : b = i
      · exact (one ρ).congr (by simp [N, ha, hb])
      · exact (zero ρ).congr (by simp [N, ha, Pi.single_eq_of_ne hb])
    · exact (h a b).congr (by simp [N, ha])
  exact (determinant hN).congr fun z ↦ (Matrix.adjugate_apply _ _ _).symm

def inverse [DecidableEq R] (h : ∀ i j, Formula ρ (fun z ↦ M z i j)) (i j : ι) :
    Formula ρ (fun z ↦ (M z)⁻¹ i j) :=
  ((determinant h).inv.mul (cofactor h i j)).congr fun z ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]

end VibeMath.Algebraic.Formula

namespace VibeMath.MixedArea.Faces
open VibeMath.Algebraic
variable {R Z : Type*} [CommRing R] {ρ : Z → R →+* ℝ} {D : Z → Gram}

def systemFormula (h : ∀ i j, Formula ρ (fun z ↦ D z i j)) (I : Face) (i j : Index) :
    Formula ρ (fun z ↦ system (D z) I i j) := by
  cases i with
  | none =>
    cases j with
    | none => exact Formula.zero ρ
    | some _ => exact Formula.one ρ
  | some a =>
    cases j with
    | none =>
      by_cases ha : a ∈ I
      · exact (Formula.one ρ).neg.congr (by simp [system, ha])
      · exact (Formula.zero ρ).congr (by simp [system, ha])
    | some b =>
      by_cases ha : a ∈ I
      · exact (h a b).congr (by simp [system, ha])
      · by_cases hb : a = b
        · exact (Formula.one ρ).congr (by subst b; simp [system, ha])
        · exact (Formula.zero ρ).congr (by simp [system, ha, hb])

theorem solution_entry (M : Gram) (I : Face) (i : Index) :
    solution M I i = (system M I)⁻¹ i none := by
  have hrhs : rhs 1 = Pi.single none 1 := by
    funext j
    cases j <;> simp [rhs]
  rw [solution, hrhs, Matrix.mulVec_single_one]
  rfl

variable [DecidableEq R]

def solutionFormula (h : ∀ i j, Formula ρ (fun z ↦ D z i j)) (I : Face) (i : Index) :
    Formula ρ (fun z ↦ solution (D z) I i) :=
  (Formula.inverse (systemFormula h I) i none).congr fun _ ↦ (solution_entry _ _ _).symm

def testRetained (h : ∀ i j, Formula ρ (fun z ↦ D z i j)) (I : Face) :
    Decision ρ (fun z ↦ Retained (D z) I) :=
  (Formula.determinant (systemFormula h I)).neZero.and
    (Decision.all (fun i ↦ (solutionFormula h I (some i)).nonneg))

def testBound {v : Z → ℝ} (h : ∀ i j, Formula ρ (fun z ↦ D z i j)) (hv : Formula ρ v) :
    Decision ρ (fun z ↦ ∀ I ∈ faces, Retained (D z) I → score (D z) I ≤ v z) :=
  Decision.allIn faces fun I ↦ (testRetained h I).imp ((solutionFormula h I none).le hv)

end VibeMath.MixedArea.Faces
end
