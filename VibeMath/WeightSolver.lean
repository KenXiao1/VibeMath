module

public import VibeMath.FaceSystems

/-!
# Finite maximization on the weights simplex

A singular stationary face admits a perturbation to a smaller face with the
same area. Thus one of the seven nonsingular, nonnegative candidates attains
the maximum. Ties, coincident generators and segment generators are allowed.
-/

@[expose] public section
namespace VibeMath.MixedArea.Faces
noncomputable section
open scoped NNReal Pointwise Matrix

variable {G : Fin 3 → Generator} {w : Fin 3 → ℝ≥0}

private lemma sum_rows {D : Gram} {I : Face} {x y : Fin 3 → ℝ} {c : ℝ}
    (hx : ∀ i ∉ I, x i = 0) (hy : ∀ i ∈ I, (D *ᵥ y) i = c) :
    x ⬝ᵥ D *ᵥ y = (∑ i, x i) * c := by
  rw [dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · rw [hy i hi]
  · rw [hx i hi, zero_mul, zero_mul]

theorem stationary_area {I : Face} {c : ℝ} (hw : w ∈ Weights)
    (hz : ∀ i ∉ I, realWeights w i = 0)
    (hr : ∀ i ∈ I, (gram G *ᵥ realWeights w) i = c) :
    2 * area (blend G w).shape = c := by
  rw [← gram_area]
  exact (sum_rows hz hr).trans (by rw [realWeights_sum hw, one_mul])

private theorem perturbation (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape)
    (hs : (system (gram G) (active w)).det = 0) :
    ∃ v : Fin 3 → ℝ, (∑ i, v i) = 0 ∧ (∃ i, v i < 0) ∧
      (∀ i ∉ active w, v i = 0) ∧ ∀ i ∈ active w, (gram G *ᵥ v) i = 0 := by
  obtain ⟨y, hy, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  have hy0 : rhs 0 = 0 := by funext i; cases i <;> rfl
  obtain ⟨hsum, hr, hz⟩ := (system_iff _ _ y 0).mp (he.trans hy0.symm)
  have hsym := Matrix.dotProduct_transpose_mulVec (gram G) (realWeights w) (coords y)
  rw [gram_symm G, sum_rows (fun _ h ↦ inactive h) hr,
    sum_rows hz (stationary G hw hm), realWeights_sum hw, hsum, one_mul, zero_mul] at hsym
  refine ⟨coords y, hsum, ?_, hz, fun i hi ↦ (hr i hi).trans hsym⟩
  by_contra! hn
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hn i)).mp hsum
  apply hy
  funext i
  cases i with
  | none => exact hsym
  | some i => exact h i (Finset.mem_univ i)

/-- Move in the kernel until a positive coordinate first reaches zero. -/
private theorem shrink (hw : w ∈ Weights) {v : Fin 3 → ℝ} (hsum : ∑ i, v i = 0)
    (hn : ∃ i, v i < 0) (hz : ∀ i ∉ active w, v i = 0) :
    ∃ (z : Fin 3 → ℝ≥0) (t : ℝ), z ∈ Weights ∧ active z ⊂ active w ∧
      realWeights z = realWeights w + t • v := by
  let J := Finset.univ.filter fun i ↦ v i < 0
  have hj (i) : i ∈ J ↔ v i < 0 := by simp [J]
  obtain ⟨i, hi⟩ := hn
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image J (fun j ↦ realWeights w j / -v j)
    ⟨i, (hj i).mpr hi⟩
  have hk' := (hj k).mp hk
  have hkw : k ∈ active w := by
    by_contra hk0
    exact hk'.ne (hz k hk0)
  let t := realWeights w k / -v k
  have ht : 0 < t := div_pos (mem_active.mp hkw) (neg_pos.mpr hk')
  let x := realWeights w + t • v
  have hx (j) : 0 ≤ x j := by
    change 0 ≤ realWeights w j + t * v j
    rcases lt_or_ge (v j) 0 with h|h
    · have hb : t * -v j ≤ realWeights w j :=
        (le_div_iff₀ (neg_pos.mpr h)).mp (hmin j ((hj j).mpr h))
      linarith
    · exact add_nonneg (w j).property (mul_nonneg ht.le h)
  let z : Fin 3 → ℝ≥0 := fun j ↦ ⟨x j, hx j⟩
  have hsub : active z ⊆ active w := by
    intro j hjz
    by_contra hjw
    have h : 0 < realWeights w j + t * v j := mem_active.mp hjz
    simp [inactive hjw, hz j hjw] at h
  refine ⟨z, t, ⟨fun _ ↦ zero_le, ?_⟩, (Finset.ssubset_iff_of_subset hsub).mpr ⟨k, hkw, ?_⟩, rfl⟩
  · apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    change ∑ j, x j = 1
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, realWeights_sum hw, mul_zero, add_zero]
  · intro hkz
    have hkx : 0 < realWeights w k + t * v k := mem_active.mp hkz
    have h : t * -v k = realWeights w k := div_mul_cancel₀ _ (neg_ne_zero.mpr hk'.ne)
    linarith

theorem singular_reduction (hw : w ∈ Weights)
    (hm : ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape)
    (hs : (system (gram G) (active w)).det = 0) :
    ∃ z ∈ Weights, active z ⊂ active w ∧ area (blend G z).shape = area (blend G w).shape := by
  obtain ⟨v, hsum, hn, hz, hr⟩ := perturbation hw hm hs
  obtain ⟨z, t, hwz, hsub, he⟩ := shrink hw hsum hn hz
  refine ⟨z, hwz, hsub, mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ?_⟩
  apply stationary_area (I := active w) hwz
  · exact fun _ hi ↦ inactive (fun hi' ↦ hi (hsub.1 hi'))
  · intro i hi
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, hr i hi,
      smul_zero, add_zero, stationary G hw hm i hi]

/-- A maximizer with the fewest positive weights has a nonsingular system. -/
theorem nonsingular_max (G : Fin 3 → Generator) :
    ∃ w ∈ Weights, (∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape) ∧
      (system (gram G) (active w)).det ≠ 0 := by
  classical
  let P := fun n ↦ ∃ w ∈ Weights, (active w).card = n ∧
    ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G w).shape
  have h : ∃ n, P n := by
    obtain ⟨w, hw, hm⟩ := exists_max_weights G
    exact ⟨_, w, hw, rfl, hm⟩
  obtain ⟨w, hw, hc, hm⟩ := Nat.find_spec h
  refine ⟨w, hw, hm, fun hs ↦ ?_⟩
  obtain ⟨z, hz, hsub, he⟩ := singular_reduction hw hm hs
  have hp : P (active z).card := ⟨z, hz, rfl, fun v hv ↦ (hm v hv).trans_eq he.symm⟩
  exact (Finset.card_lt_card hsub).not_ge (hc.trans_le (Nat.find_min' h hp))

def weightsOf (D : Gram) (I : Face) (i : Fin 3) := (coords (solution D I) i).toNNReal

def score (D : Gram) (I : Face) : ℝ := solution D I none

theorem retained_spec {I : Face} (h : Retained (gram G) I) :
    weightsOf (gram G) I ∈ Weights ∧
      2 * area (blend G (weightsOf (gram G) I)).shape = score (gram G) I := by
  obtain ⟨hs, hr, hz⟩ := (system_iff _ _ _ 1).mp (solve h.1)
  have hcoe : realWeights (weightsOf (gram G) I) = coords (solution (gram G) I) :=
    funext fun i ↦ Real.coe_toNNReal _ (h.2 i)
  have hw : weightsOf (gram G) I ∈ Weights := by
    refine ⟨fun _ ↦ zero_le, NNReal.coe_injective ?_⟩
    rw [NNReal.coe_sum, NNReal.coe_one]
    change ∑ i, realWeights (weightsOf (gram G) I) i = 1
    rw [hcoe, hs]
  exact ⟨hw, stationary_area (I := I) hw (by rwa [hcoe]) (by rw [hcoe]; exact hr)⟩

/-- At least one retained value dominates twice the area for *all* simplex weights. -/
theorem retained_max (G : Fin 3 → Generator) :
    ∃ I ∈ faces, Retained (gram G) I ∧
      ∀ v ∈ Weights, 2 * area (blend G v).shape ≤ score (gram G) I := by
  obtain ⟨w, hw, hm, hn⟩ := nonsingular_max G
  have hy : solution (gram G) (active w) =
      extend (realWeights w) (2 * area (blend G w).shape) := by
    apply solution_eq hn
    exact (system_iff _ _ _ _).mpr
      ⟨realWeights_sum hw, stationary G hw hm, fun _ h ↦ inactive h⟩
  refine ⟨active w, mem_faces.mpr (active_nonempty hw), ⟨hn, ?_⟩, ?_⟩
  · rw [hy]
    exact fun i ↦ (w i).property
  · rw [score, hy]
    exact fun v hv ↦ mul_le_mul_of_nonneg_left (hm v hv) (by norm_num)

instance (D : Gram) : DecidablePred (Retained D) :=
  fun _ ↦ by unfold Retained; infer_instance

def retained (D : Gram) := faces.filter (Retained D)

theorem retained_nonempty (G : Fin 3 → Generator) : (retained (gram G)).Nonempty := by
  obtain ⟨I, hI, hr, _⟩ := retained_max G
  exact ⟨I, Finset.mem_filter.mpr ⟨hI, hr⟩⟩

/-- Compare the common row values of the nonsingular, nonnegative candidates. -/
def winner (G : Fin 3 → Generator) : Face :=
  (Finset.exists_max_image _ (score (gram G)) (retained_nonempty G)).choose

theorem winner_spec (G : Fin 3 → Generator) :
    winner G ∈ retained (gram G) ∧
      ∀ I ∈ retained (gram G), score (gram G) I ≤ score (gram G) (winner G) :=
  (Finset.exists_max_image _ (score (gram G)) (retained_nonempty G)).choose_spec

def bestWeights (G : Fin 3 → Generator) := weightsOf (gram G) (winner G)

theorem bestWeights_max (G : Fin 3 → Generator) :
    bestWeights G ∈ Weights ∧
      ∀ v ∈ Weights, area (blend G v).shape ≤ area (blend G (bestWeights G)).shape := by
  obtain ⟨hw, he⟩ := retained_spec (Finset.mem_filter.mp (winner_spec G).1).2
  obtain ⟨I, hI, hr, hm⟩ := retained_max G
  refine ⟨hw, fun v hv ↦ ?_⟩
  have hb := (hm v hv).trans ((winner_spec G).2 I (Finset.mem_filter.mpr ⟨hI, hr⟩))
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp (hb.trans_eq he.symm)

/-- A bound on all seven retained scores is equivalent to a bound on the continuous problem. -/
theorem upper_iff (G : Fin 3 → Generator) (b : ℝ) :
    (∀ I ∈ faces, Retained (gram G) I → score (gram G) I ≤ b) ↔
      (∀ v ∈ Weights, 2 * area (blend G v).shape ≤ b) := by
  constructor
  · intro h v hv
    obtain ⟨I, hI, hr, hm⟩ := retained_max G
    exact (hm v hv).trans (h I hI hr)
  · intro h I _ hr
    obtain ⟨hw, he⟩ := retained_spec hr
    exact he.symm.trans_le (h _ hw)

end
end VibeMath.MixedArea.Faces
