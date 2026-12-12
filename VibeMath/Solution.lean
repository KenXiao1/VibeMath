module

public import VibeMath.Regions
public import VibeMath.Strict

/-!
# The two conclusions of MathOverflow 352563

For every fixed triangle the displayed pair is optimal. Its coverage has a
sharp infimum over all triangles, and no triangle attains that infimum.
-/

@[expose] public section
namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563 MixedArea

def bestCoverage (T : Triangle) := coverage (maximizingPair T)

theorem cutoff_lt_best (T : Triangle) : cutoff < bestCoverage T := by
  obtain ⟨q, hq⟩ := strict T
  exact hq.trans_le (maximizingPair_optimal T q)

open Filter Topology in
/-- Approaching the flat triangle at any positive heights tending to zero
forces the actual optimal values to converge to the sharp constant. -/
theorem best_coverage_limit {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hp : ∀ i, 0 < h i) (hz : Tendsto h l (𝓝 0)) :
    Tendsto (fun i ↦ bestCoverage (skinny (hp i))) l (𝓝 ((18 - 8 * Real.sqrt 2) / 7)) := by
  rw [← cutoff_value]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i ↦ (cutoff_lt_best (skinny (hp i))).le)
    (fun i ↦ thin_packing (hp i) (maximizingPair _))
  simpa using (((hz.const_mul 240).const_add 1).pow 2).const_mul cutoff

theorem best_infimum : IsGLB (range bestCoverage) cutoff := by
  constructor
  · rintro _ ⟨T, rfl⟩
    exact (cutoff_lt_best T).le
  · intro b hb
    by_contra! h
    obtain ⟨T, hT⟩ := thin ((b - cutoff) / 2) (by linarith)
    have hl : b ≤ bestCoverage T := hb (mem_range_self T)
    have hu : bestCoverage T ≤ cutoff + (b - cutoff) / 2 := hT (maximizingPair T)
    linarith

/-- The pair of finite hulls is optimal in every triangle. The optimal values
have the stated greatest lower bound, which is absent from their range. -/
theorem solution :
    (∀ T : Triangle,
      let D := directionsAt T (minimizingChart T)
      let p := maximizingPair T
      p.piece = convexHull ℝ (range D.firstPoints) ∧
      p.motion '' p.piece = convexHull ℝ (range D.secondPoints) ∧
      IsAlgebraic (Exact.input T) (coverage p) ∧
      (∀ a j, IsAlgebraic (Exact.input T) (D.firstPoints a j)) ∧
      (∀ a j, IsAlgebraic (Exact.input T) (D.secondPoints a j)) ∧
      (∀ q : Packing T, coverage q ≤ coverage p) ∧
      Admissible T p.piece (p.motion '' p.piece) ∧
      ∀ s t, Admissible T s t →
        volume.real s + volume.real t ≤ volume.real p.piece + volume.real (p.motion '' p.piece)) ∧
    IsGLB (range bestCoverage) ((18 - 8 * Real.sqrt 2) / 7) ∧
    (18 - 8 * Real.sqrt 2) / 7 ∉ range bestCoverage := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    obtain ⟨ha, hb, hv, hx, hy, hm⟩ := exact_solution T
    exact ⟨ha, hb, hv, hx, hy, hm, packing_admissible _, fun _ _ h ↦ h.area_le⟩
  · rw [← cutoff_value]
    exact best_infimum
  · rw [← cutoff_value]
    rintro ⟨T, hT⟩
    exact (cutoff_lt_best T).ne hT.symm

/-- The upstream conjunction fails precisely at the request for a worst triangle. -/
theorem disproof_of_solution :
    ¬ ∃ (best : (T : Triangle) → Packing T) (worst : Triangle),
      (∀ (T : Triangle) (p : Packing T), coverage p ≤ coverage (best T)) ∧
      (∀ T : Triangle, coverage (best worst) ≤ coverage (best T)) := by
  obtain ⟨hopt, hglb, hn⟩ := solution
  rintro ⟨best, worst, hb, hw⟩
  have hl : bestCoverage worst ∈ lowerBounds (range bestCoverage) := by
    rintro _ ⟨T, rfl⟩
    obtain ⟨_, _, _, _, _, hm, _⟩ := hopt T
    exact (hb worst _).trans ((hw T).trans (hm (best T)))
  exact hn ⟨worst, le_antisymm (hglb.2 hl) (hglb.1 (mem_range_self worst))⟩

end
end VibeMath
