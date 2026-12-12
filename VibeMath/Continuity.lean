module

public import VibeMath.ChartTests

/-!
# Attainment on the closed direction charts

The matrix is continuous even when a vertex attaining a support changes.
The maximum of the quadratic form over the compact weights simplex is therefore
continuous. This gives attainment before any use of the finite root procedure.
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open Set OMA.S_mo_352563
open scoped NNReal Matrix

variable (T : Triangle)

/-- The objective of the outer minimization. -/
def value (c : Chart) : ℝ :=
  let D := directionsAt T c
  area (D.W D.weights)

private theorem continuous_ortho (σ δ : Bool) {v : Rectangle → Plane} (hv : Continuous v) :
    Continuous (fun r : Rectangle ↦ orthogonal σ δ r.1 (v r)) := by
  have hc (x y : ℝ) : vec x y = x • vec 1 0 + y • vec 0 1 := by
    apply vec_ext <;> simp [vec]
  simp only [orthogonal_apply, chartX, chartY]
  conv => enter [1, r]; rw [hc]
  fun_prop (disch := intro x; positivity)

private theorem continuous_second_vertices (i : ChartIndex) {t : Rectangle → ℝ}
    (ht : Continuous t) (m : Fin 3) :
    Continuous fun r : Rectangle ↦ vertices (directionsAt T (i, r)).secondBasis
      (directionsAt T (i, r)).secondOrigin (t r) m := by
  have he (r : Rectangle) :
      vertices (directionsAt T (i, r)).secondBasis
          (directionsAt T (i, r)).secondOrigin (t r) m =
        orthogonal i.2.1 i.2.2 r.1 (Exact.corners (cyclic T i.1) (t r) m) := by
    dsimp only [directionsAt]
    erw [Exact.second_corners]
    rfl
  simp_rw [he]
  apply continuous_ortho
  fin_cases m <;> dsimp [Exact.corners] <;> fun_prop

private theorem continuous_cost (B : BasisMap) {s : Rectangle → ℝ} (hs : Continuous s)
    {v : Rectangle → Fin 3 → Plane} (hv : ∀ m, Continuous fun r ↦ v r m) :
    Continuous fun r ↦ vertexCost B (s r) (v r) := by
  simp only [vertexCost, vertexMax, roof, add_apply,
    smul_apply, smul_eq_mul]
  fun_prop

theorem continuous_gram (i : ChartIndex) (m n : Fin 3) :
    Continuous fun r : Rectangle ↦ gram (directionsAt T (i, r)).generators m n := by
  let D (r : Rectangle) := directionsAt T (i, r)
  let rt (r : Rectangle) := vertices (D r).secondBasis (D r).secondOrigin 1
  let rv (r : Rectangle) := vertices (D r).secondBasis (D r).secondOrigin (D r).other
  have hs : Continuous (fun r : Rectangle ↦ ((D r).s : ℝ)) := by
    change Continuous fun r : Rectangle ↦ r.2.val
    fun_prop
  have ho : Continuous (fun r : Rectangle ↦ ((D r).other : ℝ)) := continuous_const.sub hs
  have ht (j) : Continuous (fun r ↦ rt r j) := continuous_second_vertices T i continuous_const j
  have hv (j) : Continuous (fun r ↦ rv r j) := continuous_second_vertices T i ho j
  let B := (cyclic T i.1).basis
  let C := factor B
  have h₁ := continuous_cost B (s := fun _ ↦ 1) continuous_const ht
  have h₂ := continuous_cost B (s := fun _ ↦ 1) continuous_const hv
  have h₃ := continuous_cost B hs ht
  have h₄ := continuous_cost B hs hv
  have h (r : Rectangle) :
      gram (directionsAt T (i, r)).generators =
        matrixOf C (C * vertexCost B 1 (rt r)) (C * vertexCost B 1 (rv r))
          (C * vertexCost B (D r).s (rt r)) (C * vertexCost B (D r).s (rv r)) := by
    rw [Directions.gram_vertex, Directions.vertexMatrix, fromVertices,
      ← (directionsAt T (i, r)).factors.1]
    rfl
  simp_rw [h]
  have hC : Continuous (fun _ : Rectangle ↦ C) := continuous_const
  match m, n with
  | 0, 0 => exact hC
  | 0, 1 => exact hC.mul h₁
  | 0, 2 => exact hC.add (hC.mul h₂)
  | 1, 0 => exact hC.mul h₁
  | 1, 1 => exact hC
  | 1, 2 => exact hC.add (hC.mul h₃)
  | 2, 0 => exact hC.add (hC.mul h₂)
  | 2, 1 => exact hC.add (hC.mul h₃)
  | 2, 2 => exact hC.add (continuous_const.mul (hC.mul h₄))

theorem continuous_weighted_area (i : ChartIndex) :
    Continuous (fun z : Rectangle × (Fin 3 → ℝ≥0) ↦ area ((directionsAt T (i, z.1)).W z.2)) := by
  let G (r : Rectangle) := (directionsAt T (i, r)).generators
  have hc (m n : Fin 3) : Continuous fun r ↦ gram (G r) m n := continuous_gram T i m n
  have he (z : Rectangle × (Fin 3 → ℝ≥0)) :
      area ((directionsAt T (i, z.1)).W z.2) =
        (∑ j, realWeights z.2 j * (gram (G z.1) *ᵥ realWeights z.2) j) / 2 := by
    rw [gram_area]
    exact (mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)).symm
  simp_rw [he]
  simp only [Matrix.mulVec, dotProduct, realWeights]
  have hc' (m n : Fin 3) : Continuous
      fun z : Rectangle × (Fin 3 → ℝ≥0) ↦ gram (G z.1) m n := (hc m n).comp continuous_fst
  fun_prop

theorem continuous_value (i : ChartIndex) : Continuous fun r : Rectangle ↦ value T (i, r) := by
  let f := fun (r : Rectangle) w ↦ area ((directionsAt T (i, r)).W w)
  have he (r : Rectangle) : value T (i, r) = sSup (f r '' Weights) := by
    let D := directionsAt T (i, r)
    refine IsGreatest.csSup_eq (s := f r '' Weights) (a := value T (i, r)) ?_ |>.symm
    refine ⟨⟨D.weights, D.weights_max.1, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact D.weights_max.2 w hw
  simp_rw [he]
  exact (isCompact_stdSimplex ℝ≥0 (Fin 3)).continuous_sSup (f := f)
    (continuous_weighted_area T i)

theorem exists_min_chart : ∃ c : Chart, ∀ d : Chart, value T c ≤ value T d := by
  have he (i : ChartIndex) : ∃ r : Rectangle,
      ∀ s : Rectangle, value T (i, r) ≤ value T (i, s) := by
    have hn : (univ : Set Rectangle).Nonempty :=
      ⟨(⟨0, by constructor <;> norm_num⟩, ⟨0, le_rfl, zero_le_one⟩), mem_univ _⟩
    obtain ⟨r, _, hr⟩ := isCompact_univ.exists_isMinOn hn (continuous_value T i).continuousOn
    exact ⟨r, fun _ ↦ hr (mem_univ _)⟩
  choose r hr using he
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i ↦ value T (i, r i))
    Finset.univ_nonempty
  exact ⟨(i, r i), fun d ↦ (hi d.1 (Finset.mem_univ _)).trans (hr d.1 d.2)⟩

end
end VibeMath.MixedArea
