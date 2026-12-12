module

public import VibeMath.Algebraic.Formula
public import VibeMath.Algebraic.Selection

/-!
# Fields of the samples

All polynomial roots and midpoints used by the finite selection are algebraic
over any field over which the initial coefficients are algebraic.
-/

@[expose] public section
namespace VibeMath.Algebraic
noncomputable section
open Polynomial

variable {R Z : Type*} [CommRing R] {φ : R →+* ℝ} {L : Subfield ℝ}

/-- A rational formula evaluated in a subfield stays in the same subfield. -/
theorem Formula.mem {ρ : Z → R →+* ℝ} {f : Z → ℝ} (h : Formula ρ f)
    {z : Z} (hz : ∀ a, ρ z a ∈ L) : f z ∈ L := by
  obtain ⟨a, b, hx, _⟩ := h.spec (fun _ _ ↦ ∅) z z (fun _ _ ↦ .refl _)
  rw [hx.eq]
  exact L.div_mem (hz _) (hz _)

theorem extend_mem (h : ∀ a, φ a ∈ L) {x : ℝ} (hx : x ∈ L) (p : R[X]) :
    extend φ x p ∈ L := by
  change p.eval₂ φ x ∈ L
  rw [eval₂_eq_sum, Polynomial.sum_def]
  exact L.sum_mem fun _ _ ↦ L.mul_mem (h _) (L.pow_mem hx _)

abbrev realClosure (F : Type*) [Field F] [Algebra F ℝ] : Subfield ℝ :=
  (algebraicClosure F ℝ).toSubfield

variable {F : Type*} [Field F] [Algebra F ℝ]

theorem mem_realClosure {x : ℝ} : x ∈ realClosure F ↔ IsAlgebraic F x :=
  mem_algebraicClosure_iff

theorem root_mem (h : ∀ a, φ a ∈ realClosure F) {G : Finset R[X]} {x : ℝ}
    (hx : x ∈ rootsOf φ G) : x ∈ realClosure F := by
  obtain ⟨p, _, hn, he⟩ := mem_rootsOf.mp hx
  let K := algebraicClosure F ℝ
  let ψ : R →+* K := φ.codRestrict K h
  have hψ : (p.map ψ).map (algebraMap K ℝ) = p.map φ := by rw [map_map]; rfl
  have ha : IsAlgebraic K x := by
    refine ⟨p.map ψ, ?_, ?_⟩
    · intro hp
      rw [hp, Polynomial.map_zero] at hψ
      exact hn hψ.symm
    · rw [aeval_def, ← eval_map, hψ, he]
  exact mem_realClosure.mpr (ha.restrictScalars F)

theorem bounded_mem (h : ∀ a, φ a ∈ realClosure F) {G : Finset R[X]} {x : window}
    (hx : x ∈ boundedSamples φ G) : x.val ∈ realClosure F := by
  have hc : ∀ a ∈ cuts φ G, a ∈ realClosure F := by
    intro a ha
    simp only [cuts, Finset.mem_insert] at ha
    rcases ha with rfl|rfl|ha
    · exact (realClosure F).neg_mem (one_mem _)
    · exact one_mem _
    · exact root_mem h ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  change y.val ∈ realClosure F
  rcases Finset.mem_union.mp (Finset.mem_filter.mp y.property).1 with hy|hy
  · exact hc _ hy
  · obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hy
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    rw [← he]
    exact (realClosure F).div_mem ((realClosure F).add_mem (hc _ ha) (hc _ hb))
      (by simp)

theorem candidates_mem [DecidableEq R] (h : ∀ a, φ a ∈ realClosure F)
    {G : Finset (Tower R)} {z : Point} (hz : z ∈ candidates φ G) :
    z.v ∈ realClosure F ∧ z.q.val ∈ realClosure F ∧ z.u.val ∈ realClosure F ∧
      ∀ p, atPoint φ z p ∈ realClosure F := by
  obtain ⟨v, hv, hl⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨q, hq, hm⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
  have hv' := root_mem h hv
  have hq' := bounded_mem (extend_mem h hv') hq
  have hu' := bounded_mem (extend_mem (extend_mem h hv') hq') hu
  exact ⟨hv', hq', hu', extend_mem (extend_mem (extend_mem h hv') hq') hu'⟩

end
end VibeMath.Algebraic
