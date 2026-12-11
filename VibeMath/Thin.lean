module

public import VibeMath.ThinTriangle

/-!
# Every packing of a thin triangle

Every packing of the triangle with vertices `(0,0)`, `(1,0)`, `(1-d,h)` covers at most
`cutoff * (1 + 240 h)^2` of it. The separator from Hahn–Banach is written in one of two
frames, after exchanging the copies if necessary, so that both coefficients are nonnegative.
-/

@[expose] public section

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {h : ℝ}

lemma flat_frame (o X : Plane) (h : ℝ) (hX : X 0 ^ 2 = 1) (hX' : X 1 = 0) :
    flatMetric o X (vec 0 h) h := by
  intro x y z w
  rw [plane_dist_sq]
  simp [frame, vec, hX']
  linear_combination (x - z) ^ 2 * hX

lemma functional_frame (f : StrongDual ℝ Plane) (o X Y : Plane) (z : XY) :
    f (frame o X Y z) = z.1 * f X + z.2 * f Y + f o := by
  simp [frame, map_add, map_smul, smul_eq_mul]

/-- One sign pattern of the separator, written in a frame where the triangle is a tent. -/
lemma thin_side {o X Y : Plane} {t : ℝ} (ht : t = 1 - d ∨ t = d) (hh : 0 < h)
    (hm : flatMetric o X Y h) (hj : 0 < jac X Y)
    {P : Set Plane} (g : Plane ≃ᵢ Plane) (hP : IsCompact P) (hc : Convex ℝ P)
    (hn : P.Nonempty)
    (hsub : P ⊆ frame o X Y '' tent t) (himg : g '' P ⊆ frame o X Y '' tent t)
    {α β k : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : 0 < α + β)
    (hlo : ∀ z : XY, frame o X Y z ∈ P → k ≤ α * z.1 + β * z.2)
    (hhi : ∀ z w : XY, frame o X Y z ∈ P → g (frame o X Y z) = frame o X Y w →
      α * w.1 + β * w.2 ≤ k) :
    4 * volume.real P ≤ jac X Y * (cutoff * (1 + 240 * h) ^ 2) := by
  have hbij := frame_bijective o hj
  obtain ⟨ht₁, ht₂, -⟩ := tent_parameters ht
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht₁.le, ht₂.le⟩
  have hin (z : XY) (hz : frame o X Y z ∈ frame o X Y '' tent t) : z ∈ tent t := by
    obtain ⟨w, hw, he⟩ := hz
    rwa [← hbij.1 he]
  have hs_tent : frame o X Y ⁻¹' P ⊆ tent t := fun z hz ↦ hin z (hsub hz)
  have hs : IsCompact (frame o X Y ⁻¹' P) :=
    (compact_tent hti).of_isClosed_subset (hP.isClosed.preimage (frame_continuous o X Y))
      hs_tent
  have hcs : Convex ℝ (frame o X Y ⁻¹' P) := frame_preimage_convex o X Y hc
  have hns : (frame o X Y ⁻¹' P).Nonempty := by
    obtain ⟨p, hp⟩ := hn
    obtain ⟨z, rfl⟩ := hbij.2 p
    exact ⟨z, hp⟩
  obtain ⟨a, b, c, e, u, v, hg⟩ := frame_motion o X Y g hj
  have ho := flat_motion g hm hg
  have hb' := flat_bound (u := u) (v := v) (k := k) ht hh hs hcs hns ho ha hb hab
    (fun x y hxy ↦ ⟨hs_tent hxy, hin _ (by
      rw [← hg]
      exact himg (mem_image_of_mem g hxy)), hlo (x, y) hxy, hhi (x, y) _ hxy (hg x y)⟩)
  have harea : volume.real P = jac X Y * volume.real (frame o X Y ⁻¹' P) := by
    rw [← frame_area, image_preimage_eq P hbij.2]
  rw [harea]
  nlinarith [mul_le_mul_of_nonneg_left hb' hj.le]

lemma skinny_jac (hh : 0 < h) : jac (vec 1 0) (vec 0 h) = h := by
  rw [jac_eq, cross]
  simp [vec, hh.le]

lemma skinny_jac_rev (hh : 0 < h) : jac (-(vec 1 0)) (vec 0 h) = h := by
  rw [jac_eq, cross]
  simp [vec, hh.le]

lemma skinny_area (hh : 0 < h) : volume.real (skinny hh).closedInterior = h / 2 := by
  rw [skinny_image hh, frame_area, skinny_jac hh,
    area_tent ⟨by linarith [d_bounds.2], by linarith [d_pos]⟩]
  ring

/-- The thin-triangle estimate for every packing in the sense of the statement. -/
theorem thin_packing (hh : 0 < h) (p : Packing (skinny hh)) :
    coverage p ≤ cutoff * (1 + 240 * h) ^ 2 := by
  have hT : (skinny hh).closedInterior = frame 0 (vec 1 0) (vec 0 h) '' tent (1 - d) :=
    skinny_image hh
  have hT' : (skinny hh).closedInterior =
      frame (vec 1 0) (-(vec 1 0)) (vec 0 h) '' tent d := skinny_image_rev hh
  have hj : 0 < jac (vec 1 0) (vec 0 h) := by rw [skinny_jac hh]; exact hh
  have hj' : 0 < jac (-(vec 1 0)) (vec 0 h) := by rw [skinny_jac_rev hh]; exact hh
  have hm : flatMetric 0 (vec 1 0) (vec 0 h) h :=
    flat_frame 0 _ h (by simp [vec]) (by simp [vec])
  have hm' : flatMetric (vec 1 0) (-(vec 1 0)) (vec 0 h) h :=
    flat_frame _ _ h (by simp [vec]) (by simp [vec])
  obtain ⟨f, β₀, hf, hlo, hhi⟩ := packing_separator p
  have hPn : p.piece.Nonempty := p.hasInterior.mono interior_subset
  have hgP : volume.real (p.motion '' p.piece) = volume.real p.piece :=
    motion_area p.motion p.piece
  have hgc : IsCompact (p.motion '' p.piece) := p.compact_piece.image p.motion.continuous
  have hgn : (p.motion '' p.piece).Nonempty := hPn.image p.motion
  have hsub : p.piece ⊆ (skinny hh).closedInterior := p.first_inside
  have himg : p.motion '' p.piece ⊆ (skinny hh).closedInterior := p.second_inside
  have hback : p.motion.symm '' (p.motion '' p.piece) = p.piece := by
    rw [image_image]
    simp
  have hF (z : XY) : f (frame 0 (vec 1 0) (vec 0 h) z) =
      z.1 * f (vec 1 0) + z.2 * f (vec 0 h) := by
    rw [functional_frame, map_zero, add_zero]
  have hF' (z : XY) : f (frame (vec 1 0) (-(vec 1 0)) (vec 0 h) z) =
      f (vec 1 0) - z.1 * f (vec 1 0) + z.2 * f (vec 0 h) := by
    rw [functional_frame, map_neg]
    ring
  have hAB : 0 < |f (vec 1 0)| + |f (vec 0 h)| := by
    by_contra hz
    have hA0 := abs_nonneg (f (vec 1 0))
    have hB0 := abs_nonneg (f (vec 0 h))
    have h₁ : f (vec 1 0) = 0 := abs_eq_zero.mp (by linarith)
    have h₂ : f (vec 0 h) = 0 := abs_eq_zero.mp (by linarith)
    apply hf
    ext v
    have hv : v = frame 0 (vec 1 0) (vec 0 h) (v 0, v 1 / h) := by
      apply vec_ext <;> simp [frame, vec] <;> field_simp
    rw [hv, hF, h₁, h₂]
    simp
  have hcov : coverage p = 4 * volume.real p.piece / h := by
    rw [coverage_eq, skinny_area hh]
    field_simp
    ring
  rw [hcov, div_le_iff₀ hh]
  rcases le_total (f (vec 1 0)) 0 with hA | hA <;>
    rcases le_total (f (vec 0 h)) 0 with hB | hB
  · -- the first copy lies on the upper side in the standard frame
    rw [abs_of_nonpos hA, abs_of_nonpos hB] at hAB
    have := thin_side (Or.inl rfl) hh hm hj p.motion p.compact_piece p.convex_piece hPn
      (by rw [← hT]; exact hsub) (by rw [← hT]; exact himg)
      (α := -f (vec 1 0)) (β := -f (vec 0 h)) (k := -β₀) (by linarith) (by linarith)
      (by linarith)
      (fun z hz ↦ by have := hlo _ hz; rw [hF] at this; linarith)
      (fun z w hz hw ↦ by have := hhi _ hz; rw [hw, hF] at this; linarith)
    rw [skinny_jac hh] at this
    linarith
  · -- exchanged copies in the reversed frame
    rw [abs_of_nonpos hA, abs_of_nonneg hB] at hAB
    have := thin_side (Or.inr rfl) hh hm' hj' p.motion.symm hgc (mate_convex p) hgn
      (by rw [← hT']; exact himg) (by rw [hback, ← hT']; exact hsub)
      (α := -f (vec 1 0)) (β := f (vec 0 h)) (k := β₀ - f (vec 1 0)) (by linarith)
      (by linarith) (by linarith)
      (fun z hz ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        have := hhi x hx
        rw [hxz, hF'] at this
        linarith)
      (fun z w hz hw ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        rw [← hxz, IsometryEquiv.symm_apply_apply] at hw
        have := hlo x hx
        rw [hw, hF'] at this
        linarith)
    rw [skinny_jac_rev hh, hgP] at this
    linarith
  · -- original copies in the reversed frame
    rw [abs_of_nonneg hA, abs_of_nonpos hB] at hAB
    have := thin_side (Or.inr rfl) hh hm' hj' p.motion p.compact_piece p.convex_piece hPn
      (by rw [← hT']; exact hsub) (by rw [← hT']; exact himg)
      (α := f (vec 1 0)) (β := -f (vec 0 h)) (k := f (vec 1 0) - β₀) (by linarith)
      (by linarith) (by linarith)
      (fun z hz ↦ by have := hlo _ hz; rw [hF'] at this; linarith)
      (fun z w hz hw ↦ by have := hhi _ hz; rw [hw, hF'] at this; linarith)
    rw [skinny_jac_rev hh] at this
    linarith
  · -- exchanged copies in the standard frame
    rw [abs_of_nonneg hA, abs_of_nonneg hB] at hAB
    have := thin_side (Or.inl rfl) hh hm hj p.motion.symm hgc (mate_convex p) hgn
      (by rw [← hT]; exact himg) (by rw [hback, ← hT]; exact hsub)
      (α := f (vec 1 0)) (β := f (vec 0 h)) (k := β₀) (by linarith) (by linarith)
      (by linarith)
      (fun z hz ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        have := hhi x hx
        rw [hxz, hF] at this
        linarith)
      (fun z w hz hw ↦ by
        obtain ⟨x, hx, hxz⟩ := hz
        rw [← hxz, IsometryEquiv.symm_apply_apply] at hw
        have := hlo x hx
        rw [hw, hF] at this
        linarith)
    rw [skinny_jac hh, hgP] at this
    linarith

/-- Thin triangles come arbitrarily close to the cutoff from above. -/
theorem thin (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Triangle, ∀ p : Packing T, coverage p ≤ cutoff + ε := by
  set h := min (1 / 240) (ε / 720) with hh_def
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have h1 : h ≤ 1 / 240 := min_le_left _ _
  have h2 : h ≤ ε / 720 := min_le_right _ _
  refine ⟨skinny hh, fun p ↦ (thin_packing hh p).trans ?_⟩
  have hc : cutoff ≤ 1 := by
    unfold cutoff
    rw [div_le_one (by linarith [d_pos])]
    linarith [d_bounds.1]
  have hc0 : 0 ≤ cutoff := by
    have := d_pos
    unfold cutoff
    positivity
  have hsq : (1 + 240 * h) ^ 2 ≤ 1 + 720 * h := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hc0]

end
end VibeMath
