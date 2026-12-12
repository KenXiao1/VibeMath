module

public import VibeMath.Frame
public import VibeMath.Isoperimetric.BrunnMinkowski

/-!
# Selecting and scaling a weighted Minkowski sum

A generator supplies the exact area after adding positive multiples of its body.
The three generators of the construction impose upper bounds on the corresponding
mixed areas. Maximizing the quadratic area polynomial on the weights simplex
produces a body attaining the common upper bound for every feasible competitor.
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563
open scoped Pointwise NNReal

abbrev Body := ConvexBody Plane
def area (P : Body) : ℝ := volume.real (P : Set Plane)

theorem area_nonneg (P : Body) : 0 ≤ area P := ENNReal.toReal_nonneg

theorem area_smul (u : ℝ≥0) (P : Body) : area (u • P) = (u : ℝ) ^ 2 * area P := by
  have h := congrArg ENNReal.toReal (Measure.addHaar_nnreal_smul volume u (P : Set Plane))
  simpa only [area, Measure.real, ConvexBody.coe_smul', ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.coe_toReal, finrank_euclideanSpace, Fintype.card_fin] using h

/-- `coeff P` is twice the mixed area of `P` and `shape`. -/
structure Generator where
  shape : Body
  coeff : Body →ₗ[ℝ≥0] ℝ
  expand (P : Body) (t : ℝ≥0) :
    area (P + t • shape) = area P + (t : ℝ) * coeff P + (t : ℝ) ^ 2 * area shape

theorem area_add (P : Body) (G : Generator) :
    area (P + G.shape) = area P + G.coeff P + area G.shape := by
  simpa using G.expand P 1

def scaled (a : ℝ≥0) (G : Generator) : Generator where
  shape := a • G.shape
  coeff := a • G.coeff
  expand P t := by
    rw [smul_smul, G.expand, area_smul]
    simp only [NNReal.coe_mul, LinearMap.smul_apply, NNReal.smul_def, smul_eq_mul]
    ring

def joined (G H : Generator) : Generator where
  shape := G.shape + H.shape
  coeff := G.coeff + H.coeff
  expand P t := by
    rw [smul_add, ← add_assoc, H.expand, G.expand, area_add G.shape H]
    rw [H.coeff.map_add, H.coeff.map_smul]
    simp only [NNReal.smul_def, smul_eq_mul, LinearMap.add_apply]
    ring

def blend (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) : Generator :=
  joined (joined (scaled (w 0) (G 0)) (scaled (w 1) (G 1))) (scaled (w 2) (G 2))

theorem blend_shape (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) :
    (blend G w).shape = ∑ i, w i • (G i).shape := by
  simp [blend, joined, scaled, Fin.sum_univ_succ, add_assoc]

theorem blend_coeff (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) (P : Body) :
    (blend G w).coeff P = ∑ i, (w i : ℝ) * (G i).coeff P := by
  simp [blend, joined, scaled, Fin.sum_univ_succ, NNReal.smul_def, add_assoc]

theorem area_polynomial (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) :
    area (blend G w).shape =
      (w 0 : ℝ) ^ 2 * area (G 0).shape + (w 1 : ℝ) ^ 2 * area (G 1).shape +
      (w 2 : ℝ) ^ 2 * area (G 2).shape +
      (w 0 : ℝ) * (w 1 : ℝ) * (G 1).coeff (G 0).shape +
      (w 0 : ℝ) * (w 2 : ℝ) * (G 2).coeff (G 0).shape +
      (w 1 : ℝ) * (w 2 : ℝ) * (G 2).coeff (G 1).shape := by
  change area (w 0 • (G 0).shape + w 1 • (G 1).shape + w 2 • (G 2).shape) = _
  rw [(G 2).expand, (G 1).expand, area_smul, (G 2).coeff.map_add]
  rw [(G 1).coeff.map_smul (w 0), (G 2).coeff.map_smul (w 0), (G 2).coeff.map_smul (w 1)]
  simp only [NNReal.smul_def, smul_eq_mul]
  ring

theorem mixed_bound (G : Generator) (P : Body) :
    2 * Real.sqrt (area P) * Real.sqrt (area G.shape) ≤ G.coeff P := by
  let S : Set Plane := P
  let U : Set Plane := G.shape
  have hs : IsCompact S := P.isCompact
  have hu : IsCompact U := G.shape.isCompact
  have hh := BrunnMinkowski.brunn_minkowski_euclideanSpace (d := 1) P.nonempty hs.measurableSet
    G.shape.nonempty hu.measurableSet (hs.add hu).measurableSet
  norm_num only [Nat.cast_one, one_add_one_eq_two] at hh
  have h := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hs.add hu).measure_lt_top.ne) hh
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hs.measure_lt_top.ne)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hu.measure_lt_top.ne)] at h
  simp only [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at h
  change Real.sqrt (area P) + Real.sqrt (area G.shape) ≤ Real.sqrt (area (P + G.shape)) at h
  have hsq := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2
  rw [Real.sq_sqrt (area_nonneg _), area_add] at hsq
  nlinarith only [hsq, Real.sq_sqrt (area_nonneg P), Real.sq_sqrt (area_nonneg G.shape)]

abbrev Weights := stdSimplex ℝ≥0 (Fin 3)

theorem weight_vertex (i : Fin 3) : Pi.single i (1 : ℝ≥0) ∈ Weights := by
  exact single_mem_stdSimplex _ _

theorem vertex_shape (G : Fin 3 → Generator) (i : Fin 3) :
    (blend G (Pi.single i 1)).shape = (G i).shape := by
  rw [blend_shape]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h]
    exact zero_smul ℝ≥0 (G j).shape
  · simp

theorem exists_max_weights (G : Fin 3 → Generator) :
    ∃ w ∈ Weights, ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape := by
  have hc : Continuous (fun w ↦ area (blend G w).shape) := by
    simp_rw [area_polynomial]
    fun_prop
  obtain ⟨w, hw, hm⟩ := (isCompact_stdSimplex ℝ≥0 (Fin 3)).exists_isMaxOn
    ⟨_, weight_vertex 0⟩ hc.continuousOn
  exact ⟨w, hw, fun _ hv ↦ hm hv⟩

private theorem derivative_nonpos {a b c : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - t) ^ 2 * a + t * (1 - t) * b + t ^ 2 * c ≤ a) :
    b ≤ 2 * a := by
  by_contra! hb
  let d := b - 2 * a
  let k := |a - b + c| + 1
  have hd : 0 < d := by dsimp [d]; linarith
  have hk : 0 < k := by dsimp [k]; positivity
  let t := min 1 (d / (2 * k))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hd (by positivity))
  have ht' : t ≤ 1 := min_le_left _ _
  have htk : t * (2 * k) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hlow : -(k) ≤ a - b + c := by dsimp [k]; linarith [neg_abs_le (a - b + c)]
  have hn : 0 < d + t * (a - b + c) := by nlinarith [mul_le_mul_of_nonneg_left hlow ht.le]
  have := mul_pos ht hn
  dsimp [d] at this
  nlinarith only [this, h t ht ht']

theorem face_bound (G : Fin 3 → Generator) (w : Fin 3 → ℝ≥0) (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape) (i : Fin 3) :
    (G i).coeff (blend G w).shape ≤ 2 * area (blend G w).shape := by
  apply derivative_nonpos (c := area (G i).shape)
  intro t ht ht'
  let a : ℝ≥0 := ⟨1 - t, by linarith⟩
  let b : ℝ≥0 := ⟨t, ht.le⟩
  let v := a • w + b • (Pi.single i (1 : ℝ≥0))
  have hv : v ∈ Weights := by
    refine ⟨fun _ ↦ zero_le, ?_⟩
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw.2, (weight_vertex i).2, mul_one]
    ext
    change 1 - t + t = 1
    ring
  have he : (blend G v).shape = a • (blend G w).shape + b • (G i).shape := by
    rw [← vertex_shape G i]
    simp only [blend_shape, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let e : Fin 3 → ℝ≥0 := Pi.single i 1
    exact (add_smul (a * w j) (b * e j) ((G j).shape)).trans (by rw [mul_smul, mul_smul])
  have h := hm v hv
  rw [he, (G i).expand, area_smul, map_smul] at h
  change (1 - t) ^ 2 * area (blend G w).shape + t * ((1 - t) * (G i).coeff (blend G w).shape) +
    t ^ 2 * area (G i).shape ≤ _ at h
  linarith only [h]

/-- The scaled Minkowski sum satisfies all three constraints and dominates every feasible body. -/
theorem weighted_optimal (G : Fin 3 → Generator) {A : ℝ} (hA : 0 < A)
    (w : Fin 3 → ℝ≥0) (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape)
    (hW : 0 < area (blend G w).shape) :
    let W := (blend G w).shape
    let a : ℝ≥0 := ⟨A / area W, div_nonneg hA.le hW.le⟩
    (∀ i, (G i).coeff (a • W) ≤ 2 * A) ∧ area (a • W) = A ^ 2 / area W ∧
      ∀ P : Body, (∀ i, (G i).coeff P ≤ 2 * A) → area P ≤ area (a • W) := by
  intro W a
  have ha : (a : ℝ) * area W = A := div_mul_cancel₀ _ hW.ne'
  have har : area (a • W) = A ^ 2 / area W := by
    rw [area_smul]
    change (A / area W) ^ 2 * area W = _
    field_simp
  refine ⟨fun i ↦ ?_, har, fun P hp ↦ ?_⟩
  · rw [map_smul, NNReal.smul_def, smul_eq_mul]
    have hb : (G i).coeff W ≤ 2 * area W := face_bound G w hw hm i
    calc
      _ ≤ (a : ℝ) * (2 * area W) := mul_le_mul_of_nonneg_left hb a.property
      _ = 2 * ((a : ℝ) * area W) := by ring
      _ = 2 * A := by rw [ha]
  · have hav : (blend G w).coeff P ≤ 2 * A := by
      rw [blend_coeff]
      calc
        _ ≤ ∑ i, (w i : ℝ) * (2 * A) :=
          Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hp i) (w i).property)
        _ = 2 * A := by rw [← Finset.sum_mul, ← NNReal.coe_sum, hw.2]; simp
    have low := (mixed_bound (blend G w) P).trans hav
    change 2 * Real.sqrt (area P) * Real.sqrt (area W) ≤ 2 * A at low
    have hs : Real.sqrt (area P) * Real.sqrt (area W) ≤ A := by linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hs 2
    rw [mul_pow, Real.sq_sqrt (area_nonneg _), Real.sq_sqrt hW.le] at hsq
    exact har ▸ (le_div_iff₀ hW).mpr hsq

end
end VibeMath.MixedArea
