module

public import VibeMath.Continuity
public import VibeMath.FixedDirections

/-!
# The maximizing pair for every nondegenerate triangle

Minimize the maximum area of the weighted polygon over the twelve two-dimensional
charts. Continuity on each compact rectangle gives a minimum. Select directions
from finitely many polynomial root samples and compare with every packing.
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563
open scoped NNReal Pointwise

variable (T : Triangle)

theorem value_pos (c : Chart) : 0 < value T c :=
  (directionsAt T c).W_pos (directionsAt T c).weights_max

theorem value_eq {c : Chart} {w : Fin 3 → ℝ≥0} (hw : (directionsAt T c).Maximizes w) :
    value T c = area ((directionsAt T c).W w) :=
  le_antisymm (hw.2 _ (directionsAt T c).weights_max.1)
    ((directionsAt T c).weights_max.2 _ hw.1)

def atChart (c : Chart) : Packing T :=
  let D := directionsAt T c
  D.construct D.weights D.weights_max

theorem coverage_atChart (c : Chart) :
    coverage (atChart T c) = 2 * volume.real T.closedInterior / value T c :=
  (directionsAt T c).coverage_construct _ (directionsAt T c).weights_max

theorem chart_dominates (p : Packing T) : ∃ c : Chart, coverage p ≤ coverage (atChart T c) := by
  obtain ⟨c, P, hfit, hcov⟩ := chart_covers p
  rw [← hcov]
  exact ⟨c, (directionsAt T c).construct_optimal _ (directionsAt T c).weights_max P hfit⟩

/-- A chart is globally optimal exactly when its inner maximum is smallest. -/
theorem optimal_iff_min (c : Chart) :
    (∀ p : Packing T, coverage p ≤ coverage (atChart T c)) ↔
      ∀ d : Chart, value T c ≤ value T d := by
  have hpos : 0 < 2 * volume.real T.closedInterior := mul_pos (by norm_num) (triangle_area_pos T)
  constructor
  · intro h d
    have he := h (atChart T d)
    rw [coverage_atChart, coverage_atChart, div_le_div_iff₀ (value_pos T d) (value_pos T c)] at he
    exact (mul_le_mul_iff_right₀ hpos).mp he
  · intro h p
    obtain ⟨d, hd⟩ := chart_dominates T p
    apply hd.trans
    rw [coverage_atChart, coverage_atChart]
    exact div_le_div_of_nonneg_left hpos.le (value_pos T c) (h d)

namespace Exact
open VibeMath.Algebraic

/-- Every comparison in the predicate is necessary, even for tied maxima. -/
theorem below_iff (i : ChartIndex) (z : Point) :
    Below T i z ↔ 2 * value T (chart i z) ≤ z.v := by
  let D := frameAt T i z
  rw [Below, Faces.upper_iff]
  constructor
  · exact fun h ↦ h _ D.weights_max.1
  · intro h v hv
    exact (mul_le_mul_of_nonneg_left (D.weights_max.2 v hv) (by norm_num : (0 : ℝ) ≤ 2)).trans h

theorem chart_count : Fintype.card ChartIndex = 12 := by decide

/-- Project and lift on each of the twelve charts. Superfluous samples are harmless. -/
def trials : Finset Chart :=
  Finset.univ.biUnion fun i : ChartIndex ↦
    (candidates (input T).subtype (decideBelow T i).tests).image (chart i)

/-- Some sampled directions attain the true global minimum. -/
theorem trials_complete :
    ∃ c ∈ trials T, ∀ d : Chart, value T c ≤ value T d := by
  obtain ⟨c, hc⟩ := exists_min_chart T
  obtain ⟨z, hv, he⟩ := chart_surjective c (2 * value T c)
  have hz : Below T c.1 z := by rw [below_iff, hv, he]
  have hm (w : Point) (hw : Below T c.1 w) : z.v ≤ w.v := by
    rw [hv]
    exact (mul_le_mul_of_nonneg_left (hc _) (by norm_num : (0 : ℝ) ≤ 2)).trans
      ((below_iff T _ _).mp hw)
  let b := decideBelow T c.1
  obtain ⟨w, hw, hwv, hb⟩ := minimum_sample (input T).subtype b.tests (Below T c.1)
    (fun x y h ↦ (b.spec x y h).mp) z hz hm
  have hl := (below_iff T _ _).mp hb
  rw [hwv, hv] at hl
  refine ⟨chart c.1 w, Finset.mem_biUnion.mpr
    ⟨c.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩, fun d ↦ ?_⟩
  exact ((mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp hl).trans (hc d)

theorem trials_nonempty : (trials T).Nonempty := by
  obtain ⟨c, hc, _⟩ := trials_complete T
  exact ⟨c, hc⟩

theorem retained_at (c : Chart) :
    (Faces.retained (directionsAt T c).vertexMatrix).Nonempty := by
  rw [← Directions.gram_vertex]
  exact Faces.retained_nonempty _

/-- The largest retained score computed from vertex data alone is twice the inner area. -/
def evaluate (c : Chart) : ℝ :=
  let D := (directionsAt T c).vertexMatrix
  (Faces.retained D).sup' (retained_at T c) (Faces.score D)

theorem evaluate_eq (c : Chart) : evaluate T c = 2 * value T c := by
  let D := directionsAt T c
  apply le_antisymm
  · refine Finset.sup'_le (retained_at T c) _ ?_
    intro I hi
    have hr := (Finset.mem_filter.mp hi).2
    rw [← Directions.gram_vertex] at hr ⊢
    obtain ⟨hw, he⟩ := Faces.retained_spec hr
    exact he.symm.trans_le (mul_le_mul_of_nonneg_left (D.weights_max.2 _ hw) (by norm_num))
  · obtain ⟨I, hi, hr, hm⟩ := Faces.retained_max D.generators
    have hI : I ∈ Faces.retained D.vertexMatrix := by
      rw [← D.gram_vertex]
      exact Finset.mem_filter.mpr ⟨hi, hr⟩
    have hb := Finset.le_sup' (Faces.score D.vertexMatrix) hI
    apply le_trans _ hb
    rw [← D.gram_vertex]
    exact hm _ D.weights_max.1

end Exact

/-- Select the least score from the finite list. Ties may be resolved arbitrarily. -/
def minimizingChart : Chart :=
  (Finset.exists_min_image _ (Exact.evaluate T) (Exact.trials_nonempty T)).choose

theorem minimizingChart_mem : minimizingChart T ∈ Exact.trials T :=
  (Finset.exists_min_image _ (Exact.evaluate T) (Exact.trials_nonempty T)).choose_spec.1

theorem minimizingChart_spec (d : Chart) : value T (minimizingChart T) ≤ value T d := by
  obtain ⟨c, hc, hm⟩ := Exact.trials_complete T
  have he : Exact.evaluate T (minimizingChart T) ≤ Exact.evaluate T c :=
    (Finset.exists_min_image _ (Exact.evaluate T) (Exact.trials_nonempty T)).choose_spec.2 c hc
  rw [Exact.evaluate_eq, Exact.evaluate_eq] at he
  exact ((mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp he).trans (hm d)

/-- Choose directions, maximize the area on the weights simplex, scale, then anchor. -/
def maximizingPair : Packing T := atChart T (minimizingChart T)

theorem maximizingPair_optimal (p : Packing T) :
    coverage p ≤ coverage (maximizingPair T) :=
  (optimal_iff_min T _).mpr (minimizingChart_spec T) p

/-- The four contacts in terms of the input vertices, in the selected cyclic order. -/
theorem maximizingPair_contacts :
    let e := cyclic T (minimizingChart T).1.1
    let p := maximizingPair T
    let S := p.piece
    let U := p.motion '' S
    (S ∩ segment ℝ e.i e.j).Nonempty ∧ (S ∩ segment ℝ e.i e.k).Nonempty ∧
    (U ∩ segment ℝ e.j e.i).Nonempty ∧ (U ∩ segment ℝ e.j e.k).Nonempty := by
  let D := directionsAt T (minimizingChart T)
  let e := cyclic T (minimizingChart T).1.1
  have hj : D.endpoint = e.j := by
    change e.basis (1, 0) + e.i = e.j
    simp [Edge.basis_apply]
  have hk : D.thirdVertex = e.k := by
    change e.basis (0, 1) + e.i = e.k
    simp [Edge.basis_apply]
  have h := D.contacts D.weights D.weights_max
  rw [hj, hk] at h
  exact h

theorem maximizingPair_coverage :
    coverage (maximizingPair T) = 2 * volume.real T.closedInterior / value T (minimizingChart T) :=
  coverage_atChart T _

/-- The manuscript's formula `2C / v`, with both terms computed from the vertex data. -/
theorem maximizingPair_formula :
    let c := minimizingChart T
    coverage (maximizingPair T) = 2 * factor (directionsAt T c).basis / Exact.evaluate T c := by
  dsimp only
  rw [maximizingPair_coverage, Exact.evaluate_eq, (directionsAt T _).factors.1]
  unfold Directions.A
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Any minimizing directions and any maximizing weights solve the original packing problem. -/
theorem optimal_for_any_minimizer (c : Chart) (hc : ∀ d : Chart, value T c ≤ value T d)
    (w : Fin 3 → ℝ≥0) (hw : (directionsAt T c).Maximizes w) (p : Packing T) :
    coverage p ≤ coverage ((directionsAt T c).construct w hw) := by
  apply ((optimal_iff_min T c).mpr hc p).trans
  rw [coverage_atChart, Directions.coverage_construct, value_eq T hw]
  exact le_rfl

theorem coverage_isGreatest :
    IsGreatest (range fun p : Packing T ↦ coverage p) (coverage (maximizingPair T)) := by
  refine ⟨⟨maximizingPair T, rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact maximizingPair_optimal T p

end
end VibeMath.MixedArea

open OMA.S_mo_352563 in
/-- The first existential assertion of the original problem, with the manuscript's witness. -/
theorem VibeMath.exists_maximizing_family :
    ∃ best : (T : Triangle) → Packing T,
      ∀ (T : Triangle) (p : Packing T), coverage p ≤ coverage (best T) :=
  ⟨VibeMath.MixedArea.maximizingPair, VibeMath.MixedArea.maximizingPair_optimal⟩
