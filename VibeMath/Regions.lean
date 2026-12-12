module

public import VibeMath.AlgebraicOutput
public import VibeMath.Congruence

/-!
# Admissible regions with arbitrary boundaries

Replace each nonempty-interior convex set by its closure. This preserves
the two interiors and the area, so the fixed-triangle comparison also applies
when some boundary points are omitted.
-/

@[expose] public section
namespace VibeMath
open MeasureTheory Set OMA.S_mo_352563

/-- Closing an admissible convex region preserves the two-piece coverage. -/
theorem packing_of_closure {T : Triangle} {s : Set Plane} (g : Plane ≃ᵢ Plane)
    (hs : Convex ℝ s) (hi : (interior s).Nonempty)
    (inside : s ⊆ T.closedInterior) (mate_inside : g '' s ⊆ T.closedInterior)
    (separate : Disjoint (interior s) (interior (g '' s))) :
    ∃ p : Packing T, p.piece = closure s ∧ p.motion = g ∧
      coverage p = (volume (s ∪ g '' s)).toReal / (volume T.closedInterior).toReal := by
  have closed_inside := closure_minimal inside T.isCompact_closedInterior.isClosed
  have image_cl : g '' closure s = closure (g '' s) := g.toHomeomorph.image_closure s
  have same_int := hs.interior_closure_eq_interior_of_nonempty_interior hi
  have mate_int : interior (g '' closure s) = interior (g '' s) := by
    change interior (g.toHomeomorph '' closure s) = interior (g.toHomeomorph '' s)
    rw [← g.toHomeomorph.image_interior, same_int, g.toHomeomorph.image_interior]
  let p : Packing T := {
    piece := closure s
    motion := g
    compact_piece := T.isCompact_closedInterior.of_isClosed_subset isClosed_closure closed_inside
    convex_piece := hs.closure
    hasInterior := same_int.symm ▸ hi
    first_inside := closed_inside
    second_inside := image_cl ▸ closure_minimal mate_inside T.isCompact_closedInterior.isClosed
    separate := by rwa [same_int, mate_int] }
  refine ⟨p, rfl, rfl, ?_⟩
  have mate_conv : Convex ℝ (g '' s) :=
    hs.affine_image g.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap
  change (volume (closure s ∪ g '' closure s)).toReal / _ = _
  rw [image_cl, measure_congr ((closure_ae_eq_of_null_frontier (hs.addHaar_frontier volume)).union
    (closure_ae_eq_of_null_frontier (mate_conv.addHaar_frontier volume)))]

/-- A convex piece with empty interior and its congruent copy together have area zero. -/
theorem zero_area_of_empty_interior {s : Set Plane} (g : Plane ≃ᵢ Plane)
    (hs : Convex ℝ s) (hi : interior s = ∅) : volume (s ∪ g '' s) = 0 := by
  have null_of_empty {a : Set Plane} (hc : Convex ℝ a) (ha : interior a = ∅) : volume a = 0 := by
    rw [← measure_congr (interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)), ha,
      measure_empty]
  apply measure_union_null (null_of_empty hs hi)
  apply null_of_empty (hs.affine_image g.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap)
  change interior (g.toHomeomorph '' s) = ∅
  rw [← g.toHomeomorph.image_interior, hi, image_empty]

/-- Covers all convex sets, with no compactness or nonempty-interior hypothesis. -/
theorem arbitrary_pair_le {T : Triangle} {s : Set Plane} (g : Plane ≃ᵢ Plane)
    (hs : Convex ℝ s) (inside : s ⊆ T.closedInterior)
    (mate_inside : g '' s ⊆ T.closedInterior)
    (separate : Disjoint (interior s) (interior (g '' s))) :
    (volume (s ∪ g '' s)).toReal / (volume T.closedInterior).toReal ≤
      coverage (MixedArea.maximizingPair T) := by
  rcases (interior s).eq_empty_or_nonempty with hi|hi
  · rw [zero_area_of_empty_interior g hs hi, ENNReal.toReal_zero, zero_div]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · obtain ⟨p, _, _, he⟩ := packing_of_closure g hs hi inside mate_inside separate
    rw [← he]
    exact MixedArea.maximizingPair_optimal T p

/-- The two regions in the original question. Congruence here asks only for
a distance-preserving bijection between the sets themselves. -/
structure Admissible (T : Triangle) (s t : Set Plane) : Prop where
  convex_left : Convex ℝ s
  convex_right : Convex ℝ t
  inside_left : s ⊆ T.closedInterior
  inside_right : t ⊆ T.closedInterior
  congruent : Nonempty (s ≃ᵢ t)
  separate : Disjoint (interior s) (interior t)

theorem packing_admissible {T : Triangle} (p : Packing T) :
    Admissible T p.piece (p.motion '' p.piece) := by
  refine ⟨p.convex_piece, mate_convex p, p.first_inside, p.second_inside, ?_, p.separate⟩
  rw [image_eq_range]
  exact ⟨(p.motion.isometry.comp isometry_subtype_coe).isometryEquivOnRange⟩

theorem Admissible.area_union {T : Triangle} {s t : Set Plane} (h : Admissible T s t) :
    volume.real (s ∪ t) = volume.real s + volume.real t := by
  have hd : AEDisjoint volume s t := h.separate.aedisjoint.congr
    (interior_ae_eq_of_null_frontier (h.convex_left.addHaar_frontier volume)).symm
    (interior_ae_eq_of_null_frontier (h.convex_right.addHaar_frontier volume)).symm
  have hf := T.isCompact_closedInterior.measure_lt_top (μ := volume)
  exact measureReal_union₀ (h.convex_right.nullMeasurableSet volume) hd
    ((measure_mono h.inside_left).trans_lt hf).ne
    ((measure_mono h.inside_right).trans_lt hf).ne

/-- Absolute area comparison, with no boundary or dimension restrictions on competitors. -/
theorem Admissible.area_le {T : Triangle} {s t : Set Plane} (h : Admissible T s t) :
    let p := MixedArea.maximizingPair T
    volume.real s + volume.real t ≤ volume.real p.piece + volume.real (p.motion '' p.piece) := by
  obtain ⟨e⟩ := h.congruent
  obtain ⟨g, rfl⟩ := extend_congruence e
  dsimp only
  rw [← h.area_union, ← (packing_admissible (MixedArea.maximizingPair T)).area_union]
  exact (div_le_div_iff_of_pos_right (triangle_area_pos T)).mp
    (arbitrary_pair_le g h.convex_left h.inside_left h.inside_right h.separate)

open MixedArea in
/-- The two explicit lists give hulls that solve the area problem stated directly
for pairs of congruent convex regions. -/
theorem optimal_hulls (T : Triangle) :
    let D := directionsAt T (minimizingChart T)
    let A := convexHull ℝ (range D.firstPoints)
    let B := convexHull ℝ (range D.secondPoints)
    Admissible T A B ∧ (interior A).Nonempty ∧ (interior B).Nonempty ∧
      ∀ s t, Admissible T s t →
        volume.real s + volume.real t ≤ volume.real A + volume.real B := by
  let p := maximizingPair T
  have ho := (directionsAt T (minimizingChart T)).output_hulls
  dsimp only
  rw [← ho.1, ← ho.2]
  exact ⟨packing_admissible p, p.hasInterior, mate_interior p, fun _ _ h ↦ h.area_le⟩

end VibeMath
