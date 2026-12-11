module

public import VibeMath.Frame

/-!
# Packings from polygons in triangle coordinates

A compact convex set `q` of positive area in the coordinates of a frame, a coordinate map
that preserves the distances of the frame, and a separating line give a packing in the
exact sense of the statement. Its coverage is the coordinate ratio `2 |q| / |s|`.
-/

@[expose] public section

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563 Metric

/-- A convex set of positive area has interior points. -/
lemma convex_interior_nonempty {S : Set Plane} (hc : Convex ℝ S)
    (hpos : 0 < volume.real S) : (interior S).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hsub : S ⊆ frontier S := by
    intro x hx
    have hx' := subset_closure hx
    rwa [closure_eq_interior_union_frontier, h, empty_union] at hx'
  have hzero : volume S = 0 := measure_mono_null hsub (hc.addHaar_frontier volume)
  rw [Measure.real, hzero] at hpos
  simp at hpos

lemma frame_add (o X Y : Plane) (z w : XY) (t : ℝ) :
    frame o X Y (z + t • w) = frame o X Y z + t • (w.1 • X + w.2 • Y) := by
  simp only [frame, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    add_smul, mul_smul, smul_add]
  abel

/-- The frame as an equivalence of coordinates and points. -/
def frameEquiv (o X Y : Plane) (hj : 0 < jac X Y) : XY ≃ Plane :=
  Equiv.ofBijective _ (frame_bijective o hj)

lemma frameEquiv_apply (o X Y : Plane) (hj : 0 < jac X Y) (z : XY) :
    frameEquiv o X Y hj z = frame o X Y z := rfl

/-- The Euclidean motion induced by a coordinate map preserving the frame distances. -/
def frameMotion (o X Y : Plane) (hj : 0 < jac X Y) (φ ψ : XY → XY)
    (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (hiso : ∀ z w, dist (frame o X Y (φ z)) (frame o X Y (φ w)) =
      dist (frame o X Y z) (frame o X Y w)) : Plane ≃ᵢ Plane where
  toFun p := frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm p))
  invFun p := frameEquiv o X Y hj (ψ ((frameEquiv o X Y hj).symm p))
  left_inv p := by
    simp only [Equiv.symm_apply_apply, hψφ, Equiv.apply_symm_apply]
  right_inv p := by
    simp only [Equiv.symm_apply_apply, hφψ, Equiv.apply_symm_apply]
  isometry_toFun := Isometry.of_dist_eq fun p p' ↦ by
    change dist (frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm p)))
      (frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm p'))) = dist p p'
    rw [frameEquiv_apply, frameEquiv_apply, hiso, ← frameEquiv_apply o X Y hj,
      ← frameEquiv_apply o X Y hj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma frameMotion_frame (o X Y : Plane) (hj : 0 < jac X Y) (φ ψ : XY → XY)
    (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (hiso : ∀ z w, dist (frame o X Y (φ z)) (frame o X Y (φ w)) =
      dist (frame o X Y z) (frame o X Y w)) (z : XY) :
    frameMotion o X Y hj φ ψ hφψ hψφ hiso (frame o X Y z) = frame o X Y (φ z) := by
  change frameEquiv o X Y hj (φ ((frameEquiv o X Y hj).symm (frameEquiv o X Y hj z))) = _
  rw [Equiv.symm_apply_apply, frameEquiv_apply]

/-- A packing from a convex polygon in frame coordinates. -/
theorem frame_packing {T : Triangle} {o X Y : Plane} {s q : Set XY}
    (hT : T.closedInterior = frame o X Y '' s)
    (hq : IsCompact q) (hc : Convex ℝ q) (hpos : 0 < volume.real q)
    (φ ψ : XY → XY) (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (hiso : ∀ z w, dist (frame o X Y (φ z)) (frame o X Y (φ w)) =
      dist (frame o X Y z) (frame o X Y w))
    (hsub : q ⊆ s) (himg : ∀ z ∈ q, φ z ∈ s)
    {α β κ : ℝ} (hαβ : 0 < α ^ 2 + β ^ 2)
    (hlo : ∀ z ∈ q, α * z.1 + β * z.2 ≤ κ)
    (hhi : ∀ z ∈ q, κ ≤ α * (φ z).1 + β * (φ z).2) :
    ∃ p : Packing T, coverage p = 2 * volume.real q / volume.real s := by
  have hj := jac_pos_of_image hT
  have hbij := frame_bijective o hj
  have hg := frameMotion_frame o X Y hj φ ψ hφψ hψφ hiso
  have himage : frameMotion o X Y hj φ ψ hφψ hψφ hiso '' (frame o X Y '' q) =
      frame o X Y '' (φ '' q) := by
    rw [image_image, image_image]
    simp only [hg]
  refine ⟨⟨frame o X Y '' q, frameMotion o X Y hj φ ψ hφψ hψφ hiso,
    hq.image (frame_continuous o X Y), frame_convex o X Y hc, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply convex_interior_nonempty (frame_convex o X Y hc)
    rw [frame_area]
    exact mul_pos hj hpos
  · rw [hT]
    exact image_mono hsub
  · rw [himage, hT]
    exact image_mono (by rintro _ ⟨z, hz, rfl⟩; exact himg z hz)
  · rw [himage, Set.disjoint_left]
    intro p hp1 hp2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp1 hp2
    obtain ⟨ε₁, hε₁, hb₁⟩ := hp1
    obtain ⟨ε₂, hε₂, hb₂⟩ := hp2
    obtain ⟨z, rfl⟩ := hbij.2 p
    set W : Plane := α • X + β • Y
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    set t := ε / (2 * (‖W‖ + 1))
    have ht : 0 < t := by positivity
    have hsmall : ‖t • W‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      have hW := norm_nonneg W
      calc t * ‖W‖ ≤ ε / 2 := by
            unfold t
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
        _ < ε := by linarith
    have hn₁ : frame o X Y (z + t • (α, β)) ∈ frame o X Y '' q := by
      apply hb₁
      rw [frame_add, mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hsmall.trans_le (min_le_left _ _)
    have hn₂ : frame o X Y (z + (-t) • (α, β)) ∈ frame o X Y '' (φ '' q) := by
      apply hb₂
      rw [frame_add, mem_ball, dist_eq_norm, add_sub_cancel_left, neg_smul, norm_neg]
      exact hsmall.trans_le (min_le_right _ _)
    obtain ⟨z₁, hz₁, he₁⟩ := hn₁
    obtain ⟨z₂, ⟨z₃, hz₃, rfl⟩, he₂⟩ := hn₂
    have e₁ := hbij.1 he₁
    have e₂ := hbij.1 he₂
    have h₁ := hlo z₁ hz₁
    have h₂ := hhi z₃ hz₃
    rw [e₁] at h₁
    rw [e₂] at h₂
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    nlinarith [mul_pos ht hαβ]
  · exact coverage_frame _ hT rfl

end
end VibeMath
