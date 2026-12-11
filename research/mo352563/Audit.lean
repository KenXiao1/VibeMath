import VibeMath

namespace VibeMath.Audit

open MeasureTheory Set OMA.S_mo_352563

/-- The best coverage as a supremum. Defining it requires no choice of an optimizer. -/
noncomputable def optimalCoverage (T : Triangle) : ℝ :=
  sSup (range fun p : Packing T ↦ coverage p)

private theorem bounded_coverages (T : Triangle) :
    BddAbove (range (fun p : Packing T ↦ coverage p)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  change volume.real (p.piece ∪ p.motion '' p.piece) / volume.real T.closedInterior ≤ 1
  exact (div_le_one (triangle_area_pos T)).mpr
    (measureReal_mono (union_subset p.first_inside p.second_inside)
      T.isCompact_closedInterior.measure_lt_top.ne)

private theorem coverages_nonempty (T : Triangle) :
    (range (fun p : Packing T ↦ coverage p)).Nonempty := by
  obtain ⟨p, _⟩ := strict T
  exact ⟨_, ⟨p, rfl⟩⟩

theorem above_cutoff (T : Triangle) : cutoff < optimalCoverage T := by
  obtain ⟨p, hp⟩ := strict T
  exact hp.trans_le (le_csSup (bounded_coverages T) (mem_range_self p))

theorem quantitative_upper_bound {h : ℝ} (hh : 0 < h) :
    optimalCoverage (skinny hh) ≤ cutoff * (1 + 240 * h) ^ 2 :=
  csSup_le (coverages_nonempty _) (by
    rintro _ ⟨p, rfl⟩
    exact thin_packing hh p)

/-- Sharpness and nonattainment for the set of all optimal coverage values. -/
theorem sharp_unattained :
    IsGLB (range optimalCoverage) ((18 - 8 * Real.sqrt 2) / 7) ∧
      (18 - 8 * Real.sqrt 2) / 7 ∉ range optimalCoverage := by
  rw [← cutoff_value]
  constructor
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨T, rfl⟩
      exact (above_cutoff T).le
    · intro b hb
      by_contra! h
      obtain ⟨T, hT⟩ := thin ((b - cutoff) / 2) (by linarith)
      have hu : optimalCoverage T ≤ cutoff + (b - cutoff) / 2 := by
        apply csSup_le (coverages_nonempty T)
        rintro _ ⟨p, rfl⟩
        exact hT p
      have hl : b ≤ optimalCoverage T := hb (mem_range_self T)
      linarith
  · rintro ⟨T, hT⟩
    exact (above_cutoff T).ne hT.symm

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

/-- In the side-and-bisector basis the rotation sends the side direction to the bisector. -/
example (D b : ℝ) : rotMap D b (1, 0) - rotMap D b (0, 0) = (0, 1) := by
  ext <;> simp [rotMap]

end VibeMath.Audit

#print axioms VibeMath.disproof
#print axioms VibeMath.strict
#print axioms VibeMath.thin
#print axioms VibeMath.strict_lower
#print axioms VibeMath.no_worst_of_bounds
#print axioms VibeMath.reflection_packing
#print axioms VibeMath.glide_packing
#print axioms VibeMath.rotation_packing
#print axioms VibeMath.frame_packing
#print axioms VibeMath.thin_packing
#print axioms VibeMath.Audit.sharp_unattained
#print axioms VibeMath.Audit.quantitative_upper_bound
#print axioms VibeMath.Audit.packing_of_closure
#print axioms VibeMath.Audit.zero_area_of_empty_interior
