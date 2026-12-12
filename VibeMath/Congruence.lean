module

public import VibeMath.Statement

/-!
# Congruence of subsets of the Euclidean plane

A distance-preserving bijection between the pieces is the restriction of
an ambient isometry, even for lower-dimensional or nonclosed pieces.
After centering at a point, the span of its graph preserves inner products
between the two projections. The resulting linear isometry on a subspace
extends to the plane.
-/

@[expose] public section
namespace VibeMath
open Set OMA.S_mo_352563
open scoped RealInnerProductSpace

private theorem graph_isometric (G : Set (Plane × Plane))
    (h : ∀ x ∈ G, ∀ y ∈ G, ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫)
    {x y : Plane × Plane} (hx : x ∈ Submodule.span ℝ G) (hy : y ∈ Submodule.span ℝ G) :
    ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫ := by
  refine Submodule.span_induction₂
    (p := fun x y _ _ ↦ ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · exact fun x y hx hy ↦ h x hx y hy
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ hx hy
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hx, hy]
  · intro x y z _ _ _ hy hz
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hy, hz]
  · intro r x y _ _ hx
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, hx]
  · intro r x y _ _ hy
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, hy]

private theorem extend_graph (G : Set (Plane × Plane))
    (h : ∀ x ∈ G, ∀ y ∈ G, ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫) :
    ∃ U : Plane ≃ₗᵢ[ℝ] Plane, ∀ z ∈ G, U z.1 = z.2 := by
  let R := Submodule.span ℝ G
  let f : R →ₗ[ℝ] Plane := (LinearMap.fst ℝ Plane Plane).comp R.subtype
  let g : R →ₗ[ℝ] Plane := (LinearMap.snd ℝ Plane Plane).comp R.subtype
  have eq (x : R) : ‖f x‖ = ‖g x‖ := by
    have he := graph_isometric G h x.property x.property
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hg : g x = 0 := norm_eq_zero.mp (by rw [← eq, hx, norm_zero])
    exact Subtype.ext (Prod.ext hx hg)
  let e := LinearEquiv.ofInjective f inj
  let L : f.range →ₗᵢ[ℝ] Plane := {
    toLinearMap := g.comp e.symm.toLinearMap
    norm_map' := by
      intro x
      change ‖g (e.symm x)‖ = ‖x‖
      rw [← eq]
      change ‖e (e.symm x)‖ = ‖x‖
      rw [e.apply_symm_apply] }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun z hz ↦ ?_⟩
  let x : R := ⟨z, Submodule.subset_span hz⟩
  change L.extend (e x : f.range).val = g x
  rw [L.extend_apply]
  change g (e.symm (e x)) = _
  rw [e.symm_apply_apply]

/-- Congruence as metric spaces suffices for congruence by a motion of the plane. -/
theorem extend_congruence {s t : Set Plane} (e : s ≃ᵢ t) :
    ∃ g : Plane ≃ᵢ Plane, g '' s = t := by
  by_cases hs : IsEmpty s
  · have ht : IsEmpty t := Function.isEmpty e.symm
    exact ⟨IsometryEquiv.refl _, by rw [Set.isEmpty_coe_sort.mp hs, Set.isEmpty_coe_sort.mp ht,
      image_empty]⟩
  obtain ⟨o⟩ := not_isEmpty_iff.mp hs
  let pair (x : s) : Plane × Plane := (x.val - o.val, (e x).val - (e o).val)
  have hd (x y : s) : ‖(e x).val - (e y).val‖ = ‖x.val - y.val‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact e.dist_eq x y
  have hip : ∀ x ∈ range pair, ∀ y ∈ range pair, ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫ := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp only [pair, real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, hd]
  obtain ⟨U, hU⟩ := extend_graph _ hip
  let g := ((IsometryEquiv.addRight (-o.val)).trans U.toIsometryEquiv).trans
    (IsometryEquiv.addRight (e o).val)
  have hg (x : s) : g x.val = (e x).val := by
    change U (x.val + -o.val) + (e o).val = _
    rw [← sub_eq_add_neg]
    exact (eq_sub_iff_add_eq.mp (hU (pair x) (mem_range_self x)))
  refine ⟨g, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).property
  · intro y hy
    let x := e.symm ⟨y, hy⟩
    exact ⟨x, x.property, (hg x).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩

end VibeMath
