module

public import VibeMath.Statement

/-!
Area and separation for the exact MathOverflow packing definition.
-/

@[expose] public section

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {T : Triangle}

lemma triangle_area_pos (T : Triangle) : 0 < volume.real T.closedInterior := by
  rw [← T.volume_eq_volume_real_closedInterior (by simp [Plane])]
  exact T.volume_pos

lemma motion_area (g : Plane ≃ᵢ Plane) (s : Set Plane) :
    volume.real (g '' s) = volume.real s := by
  unfold Measure.real
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    g.isometry.euclideanHausdorffMeasure_image]

lemma mate_convex (p : Packing T) : Convex ℝ (p.motion '' p.piece) :=
  p.convex_piece.affine_image p.motion.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap

lemma mate_interior (p : Packing T) : (interior (p.motion '' p.piece)).Nonempty := by
  change (interior (p.motion.toHomeomorph '' p.piece)).Nonempty
  rw [← p.motion.toHomeomorph.image_interior p.piece]
  exact p.hasInterior.image _

lemma packing_ae_disjoint (p : Packing T) :
    AEDisjoint volume p.piece (p.motion '' p.piece) :=
  p.separate.aedisjoint.congr
    (interior_ae_eq_of_null_frontier (p.convex_piece.addHaar_frontier volume)).symm
    (interior_ae_eq_of_null_frontier ((mate_convex p).addHaar_frontier volume)).symm

/-- The common boundary costs no area, even if it contains a segment. -/
theorem coverage_eq (p : Packing T) :
    coverage p = 2 * volume.real p.piece / volume.real T.closedInterior := by
  change volume.real (p.piece ∪ p.motion '' p.piece) / _ = _
  rw [measureReal_union₀ ((mate_convex p).nullMeasurableSet volume) (packing_ae_disjoint p)
    p.compact_piece.measure_lt_top.ne
    (p.compact_piece.image p.motion.continuous).measure_lt_top.ne,
    motion_area, two_mul]
  rfl

/-- Separation for the two full closed pieces, including their boundary points. -/
theorem packing_separator (p : Packing T) :
    ∃ (f : StrongDual ℝ Plane) (b : ℝ), f ≠ 0 ∧
      (∀ x ∈ p.piece, f x ≤ b) ∧ ∀ x ∈ p.piece, b ≤ f (p.motion x) := by
  have hc := mate_convex p
  have hn := mate_interior p
  obtain ⟨f, b, hf, h₁, h₂⟩ := geometric_hahn_banach_of_nonempty_interior
    p.convex_piece hc.interior p.separate p.hasInterior hn
  refine ⟨f, b, hf, h₁, fun x hx ↦ ?_⟩
  have h : closure (interior (p.motion '' p.piece)) ⊆ {y | b ≤ f y} :=
    closure_minimal h₂ (isClosed_le continuous_const f.continuous)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hn] at h
  exact h (subset_closure (mem_image_of_mem p.motion hx))

end
end VibeMath
