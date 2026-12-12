module

public import VibeMath.MixedArea

/-!
# The seven stationary systems for the weights

The extra coordinate `none` stores the common row value. Keeping rows for the
inactive coordinates (as unit rows) makes all of the systems the same size.
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open scoped NNReal Pointwise Matrix

abbrev Gram := Matrix (Fin 3) (Fin 3) ℝ

def gram (G : Fin 3 → Generator) : Gram :=
  Matrix.of fun i j ↦ (G i).coeff (G j).shape

theorem coeff_symm (G H : Generator) : G.coeff H.shape = H.coeff G.shape := by
  have h := area_add G.shape H
  rw [add_comm G.shape, area_add H.shape G] at h
  linarith

theorem coeff_self (G : Generator) : G.coeff G.shape = 2 * area G.shape := by
  have h := area_smul (1 + 1) G.shape
  rw [add_smul (1 : ℝ≥0) 1 G.shape, one_smul, area_add G.shape G] at h
  norm_num at h
  linarith

theorem gram_symm (G : Fin 3 → Generator) : (gram G).IsSymm :=
  Matrix.ext fun _ _ ↦ coeff_symm _ _

def realWeights (w : Fin 3 → ℝ≥0) (i : Fin 3) : ℝ := w i

theorem realWeights_sum {w : Fin 3 → ℝ≥0} (hw : w ∈ Weights) : ∑ i, realWeights w i = 1 := by
  simp only [realWeights, ← NNReal.coe_sum, hw.2, NNReal.coe_one]

theorem gram_row (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) (i : Fin 3) :
    (gram G *ᵥ realWeights w) i = (G i).coeff (blend G w).shape := by
  rw [blend_shape, map_sum, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, NNReal.smul_def, smul_eq_mul]
  exact mul_comm _ _

theorem gram_area (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) :
    ∑ i, realWeights w i * (gram G *ᵥ realWeights w) i = 2 * area (blend G w).shape := by
  rw [← coeff_self (blend G w), blend_coeff]
  simp only [gram_row, realWeights]

/-- The support of a weight vector, excluding zero entries. -/
def active (w : Fin 3 → ℝ≥0) : Finset (Fin 3) :=
  Finset.univ.filter fun i ↦ 0 < realWeights w i

@[simp] theorem mem_active {w : Fin 3 → ℝ≥0} {i : Fin 3} :
    i ∈ active w ↔ 0 < realWeights w i := by simp [active]

theorem inactive {w : Fin 3 → ℝ≥0} {i : Fin 3} (h : i ∉ active w) : realWeights w i = 0 :=
  le_antisymm (not_lt.mp (mt mem_active.mpr h)) (w i).property

theorem active_nonempty {w : Fin 3 → ℝ≥0} (hw : w ∈ Weights) : (active w).Nonempty := by
  by_contra h
  have hz : ∑ i, realWeights w i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ inactive (fun hi ↦ h ⟨i, hi⟩)
  rw [realWeights_sum hw] at hz
  exact one_ne_zero hz

/-- The derivative inequalities are equalities on the support. -/
theorem stationary (G : Fin 3 → Generator) {w : Fin 3 → ℝ≥0} (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape) :
    ∀ i ∈ active w, (gram G *ᵥ realWeights w) i = 2 * area (blend G w).shape := by
  let c := 2 * area (blend G w).shape
  let r := gram G *ᵥ realWeights w
  have hn : ∀ i ∈ Finset.univ, 0 ≤ realWeights w i * (c - r i) := by
    intro i _
    exact mul_nonneg (w i).property (sub_nonneg.mpr
      ((gram_row G w i).trans_le (face_bound G w hw hm i)))
  have hz : ∑ i, realWeights w i * (c - r i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, realWeights_sum hw,
      one_mul, r, gram_area, c, sub_self]
  intro i hi
  have h := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mem_active.mp hi).ne')).symm

namespace Faces

abbrev Face := Finset (Fin 3)
def faces : Finset Face := Finset.univ.erase ∅

theorem faces_card : faces.card = 7 := by decide

@[simp] theorem mem_faces {I : Face} : I ∈ faces ↔ I.Nonempty := by
  simp [faces, Finset.nonempty_iff_ne_empty]

abbrev Index := Option (Fin 3)
abbrev Vector := Index → ℝ

def system (D : Gram) (I : Face) : Matrix Index Index ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | none, none => 0
    | none, some _ => 1
    | some i, none => if i ∈ I then -1 else 0
    | some i, some j => if i ∈ I then D i j else if i = j then 1 else 0

def rhs (b : ℝ) : Vector
  | none => b
  | some _ => 0

def coords (y : Vector) (i : Fin 3) : ℝ := y (some i)

def extend (x : Fin 3 → ℝ) (c : ℝ) : Vector
  | none => c
  | some i => x i

/-- The augmented system expresses both stationarity and the sum constraint.
Setting the right hand side to zero describes kernel perturbations. -/
theorem system_iff (D : Gram) (I : Face) (y : Vector) (b : ℝ) :
    system D I *ᵥ y = rhs b ↔
      ∑ i, coords y i = b ∧ (∀ i ∈ I, (D *ᵥ coords y) i = y none) ∧
        ∀ i ∉ I, coords y i = 0 := by
  have h0 : (system D I *ᵥ y) none = ∑ i, coords y i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, system, coords]
  have h1 (i : Fin 3) (hi : i ∈ I) :
      (system D I *ᵥ y) (some i) = -y none + (D *ᵥ coords y) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, system, coords, hi]
  have h2 (i : Fin 3) (hi : i ∉ I) : (system D I *ᵥ y) (some i) = coords y i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, system, coords, hi, ite_mul]
  constructor
  · intro h
    refine ⟨h0.symm.trans (congrFun h none), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have e : -y none + (D *ᵥ coords y) i = 0 :=
        (h1 i hi).symm.trans (congrFun h (some i))
      exact (neg_add_eq_zero.mp e).symm
    · exact (h2 i hi).symm.trans (congrFun h (some i))
  · rintro ⟨hb, hr, hz⟩
    funext i
    cases i with
    | none => exact h0.trans hb
    | some i =>
      by_cases hi : i ∈ I
      · rw [h1 i hi, hr i hi, neg_add_cancel]
        rfl
      · exact (h2 i hi).trans (hz i hi)

def solution (D : Gram) (I : Face) : Vector := (system D I)⁻¹ *ᵥ rhs 1

def Retained (D : Gram) (I : Face) : Prop :=
  (system D I).det ≠ 0 ∧ ∀ i, 0 ≤ coords (solution D I) i

theorem solve {D : Gram} {I : Face} (h : (system D I).det ≠ 0) :
    system D I *ᵥ solution D I = rhs 1 := by
  rw [solution, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

theorem solution_eq {D : Gram} {I : Face} (h : (system D I).det ≠ 0) {y : Vector}
    (hy : system D I *ᵥ y = rhs 1) : solution D I = y := by
  rw [solution, ← hy, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

end Faces
end
end VibeMath.MixedArea
