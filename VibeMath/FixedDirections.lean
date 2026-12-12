module

public import VibeMath.SeparatorCharts

/-!
# The fixed-direction theorem in the plane

Each coordinate minimum gives a contact point on a closed side of the
triangle. The packing has the requested orthogonal part and separating
direction and realizes the largest coverage for those directions.
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open Set OMA.S_mo_352563
open scoped NNReal

private theorem side_contacts (B : BasisMap) (o : Plane) (P : Body) (h : cost B 1 P ≤ 1) :
    let S := shift B o (anchor B P) '' (P : Set Plane)
    (S ∩ segment ℝ o (B (1, 0) + o)).Nonempty ∧
    (S ∩ segment ℝ o (B (0, 1) + o)).Nonempty := by
  obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := anchor_contacts B P
  have onSide (z : Plane) (hz : z ∈ P) (v : XY) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (he : t • v = B.symm z + anchor B P) :
      (shift B o (anchor B P) '' (P : Set Plane) ∩ segment ℝ o (B v + o)).Nonempty := by
    refine ⟨_, mem_image_of_mem _ hz, ?_⟩
    rw [segment_eq_image']
    refine ⟨t, ht, ?_⟩
    dsimp only
    rw [add_sub_cancel_right, ← map_smul, he, add_comm, shift_apply]
  constructor
  · obtain ⟨ha, _, _, hc⟩ := (anchor_placed B 1 P h y hy).1
    apply onSide y hy _ (B.symm y + anchor B P).1 ⟨ha, by linarith⟩
    exact Prod.ext (mul_one _) ((mul_zero _).trans ey.symm)
  · obtain ⟨_, hb, hc, _⟩ := (anchor_placed B 1 P h x hx).1
    apply onSide x hx _ (B.symm x + anchor B P).2 ⟨hb, hc⟩
    exact Prod.ext ((mul_zero _).trans ex.symm) (mul_one _)

private theorem map_contact (Q : Plane ≃ₗᵢ[ℝ] Plane) {S : Set Plane} {a b : Plane}
    (h : (S ∩ segment ℝ a b).Nonempty) :
    (Q '' S ∩ segment ℝ (Q a) (Q b)).Nonempty := by
  obtain ⟨x, hx, u, v, hu, hv, hs, he⟩ := h
  exact ⟨Q x, mem_image_of_mem _ hx, u, v, hu, hv, hs,
    by rw [← map_smul, ← map_smul, ← map_add, he]⟩

namespace Directions
variable {T : Triangle} (D : Directions T)

def thirdVertex := D.basis (0, 1) + D.origin

/-- The low copy touches the two sides at the low vertex and the high
copy touches both sides at the high vertex. All four contacts are on segments. -/
theorem contacts (w : Fin 3 → ℝ≥0) (hw : D.Maximizes w) :
    let p := D.construct w hw
    let S := p.piece
    let U := p.motion '' S
    (S ∩ segment ℝ D.origin D.endpoint).Nonempty ∧
    (S ∩ segment ℝ D.origin D.thirdVertex).Nonempty ∧
    (U ∩ segment ℝ D.endpoint D.origin).Nonempty ∧
    (U ∩ segment ℝ D.endpoint D.thirdVertex).Nonempty := by
  let P := D.candidate w
  obtain ⟨ha, hb, _⟩ := (D.costs P).mp (D.candidate_spec hw).1
  obtain ⟨h₁, h₂⟩ := side_contacts D.basis D.origin P ha
  obtain ⟨h₃, h₄⟩ := side_contacts D.secondBasis D.secondOrigin P hb
  have h₅ := map_contact D.orthogonalPart h₃
  have h₆ := map_contact D.orthogonalPart h₄
  have ho : D.orthogonalPart D.secondOrigin = D.endpoint := by simp [secondOrigin]
  have hi : D.orthogonalPart (D.secondBasis (1, 0) + D.secondOrigin) = D.origin := by
    rw [D.second_world]
    simp [swapCoord]
  have hk : D.orthogonalPart (D.secondBasis (0, 1) + D.secondOrigin) = D.thirdVertex := by
    rw [D.second_world]
    simp [swapCoord, thirdVertex]
  rw [ho, hi, image_image] at h₅
  rw [ho, hk, image_image] at h₆
  refine ⟨h₁, h₂, ?_⟩
  dsimp only [construct, arrange]
  rw [D.transport_image]
  exact ⟨h₅, h₆⟩

theorem construct_prescribed (w : Fin 3 → ℝ≥0) (hw : D.Maximizes w) :
    D.Prescribed (D.construct w hw) := by
  let P := D.candidate w
  refine ⟨fun x y ↦ (D.transport_sub P x y).symm, cost D.basis D.s P, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change D.level (D.first P x) ≤ _ ∧ _ ≤ D.level (D.transport P (D.first P x))
  rw [D.transport_first]
  exact (D.anchored_bounds P (D.candidate_spec hw).1 hx).2.2

/-- The maximum over actual packings with the prescribed directions is attained
by the scaled and anchored Minkowski sum, with the claimed value. -/
theorem fixed_optimum (w : Fin 3 → ℝ≥0) (hw : D.Maximizes w) :
    D.Prescribed (D.construct w hw) ∧
    coverage (D.construct w hw) = 2 * D.A / area (D.W w) ∧
    ∀ p : Packing T, D.Prescribed p → coverage p ≤ coverage (D.construct w hw) := by
  refine ⟨D.construct_prescribed w hw, D.coverage_construct w hw, fun p hp ↦ ?_⟩
  rw [← ofPacking_area p]
  exact D.construct_optimal w hw _ (D.fits_of_prescribed p hp)

end Directions
end
end VibeMath.MixedArea
