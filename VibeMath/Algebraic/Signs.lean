module

public import Mathlib

/-!
# Sign tests and finite sampling in one real variable

A test includes the zero case. The window is closed. We retain every cut
and a midpoint for each gap, so samples include isolated solutions.
-/

@[expose] public section
namespace VibeMath.Algebraic
noncomputable section
open Polynomial Set

def Same (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

namespace Same
variable {a b c d : ℝ}

theorem refl (a : ℝ) : Same a a := ⟨Iff.rfl, Iff.rfl⟩
theorem symm (h : Same a b) : Same b a := ⟨h.1.symm, h.2.symm⟩
theorem trans (h : Same a b) (k : Same b c) : Same a c := ⟨h.1.trans k.1, h.2.trans k.2⟩
theorem zero (h : Same a b) : a = 0 ↔ b = 0 := by unfold Same at h; grind
theorem nonneg (h : Same a b) : 0 ≤ a ↔ 0 ≤ b := by unfold Same at h; grind
theorem neg (h : Same a b) : Same (-a) (-b) := by unfold Same at *; grind

theorem mul (h : Same a b) (k : Same c d) : Same (a * c) (b * d) := by
  simp only [Same, mul_pos_iff, mul_neg_iff] at *
  tauto

theorem cancel_left (h : Same a b) (ha : a ≠ 0) (k : Same (a * c) (b * d)) : Same c d := by
  simp only [Same, mul_pos_iff, mul_neg_iff] at *
  grind

theorem div_pos_right (a : ℝ) (hb : 0 < b) : Same (a / b) a := by
  exact ⟨div_pos_iff_of_pos_right hb, by simp [div_lt_iff₀ hb]⟩

end Same

/-- Evaluate the coefficient ring first, then the new indeterminate. -/
def extend {R : Type*} [CommRing R] (φ : R →+* ℝ) (x : ℝ) : R[X] →+* ℝ :=
  eval₂RingHom φ x

variable {R : Type*} [CommRing R] {φ ψ : R →+* ℝ}

@[simp] theorem extend_C (φ : R →+* ℝ) (x : ℝ) (a : R) : extend φ x (C a) = φ a := by
  simp [extend]

@[simp] theorem extend_X (φ : R →+* ℝ) (x : ℝ) : extend φ x X = x := by simp [extend]

theorem extend_eval (φ : R →+* ℝ) (x : ℝ) (p : R[X]) :
    extend φ x p = (p.map φ).eval x := (eval_map _ _).symm

def Agree (S : Finset R) (φ ψ : R →+* ℝ) : Prop := ∀ p ∈ S, Same (φ p) (ψ p)

namespace Agree
variable {S U : Finset R}

theorem mono (h : Agree S φ ψ) (hu : U ⊆ S) : Agree U φ ψ :=
  fun _ hp ↦ h _ (hu hp)

theorem left [DecidableEq R] (h : Agree (S ∪ U) φ ψ) : Agree S φ ψ :=
  h.mono Finset.subset_union_left

theorem right [DecidableEq R] (h : Agree (S ∪ U) φ ψ) : Agree U φ ψ :=
  h.mono Finset.subset_union_right

theorem symm (h : Agree S φ ψ) : Agree S ψ φ := fun _ hp ↦ (h _ hp).symm

theorem trans {χ : R →+* ℝ} (h : Agree S φ ψ) (k : Agree S ψ χ) : Agree S φ χ :=
  fun _ hp ↦ (h _ hp).trans (k _ hp)

end Agree

/-- All nontrivial real roots of the specialized polynomials. Zero polynomials add no cuts. -/
def rootsOf (φ : R →+* ℝ) (G : Finset R[X]) : Finset ℝ :=
  G.biUnion fun p ↦ (p.map φ).roots.toFinset

theorem mem_rootsOf {G : Finset R[X]} {x : ℝ} :
    x ∈ rootsOf φ G ↔ ∃ p ∈ G, p.map φ ≠ 0 ∧ (p.map φ).eval x = 0 := by
  simp only [rootsOf, Finset.mem_biUnion, Multiset.mem_toFinset]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ by
    by_cases hp : p.map φ = 0
    · simp [hp]
    · simp [mem_roots hp, hp, IsRoot]

/-- No change of sign is possible inside an interval missing all nontrivial roots. -/
theorem no_cut {G : Finset R[X]} {l r : ℝ}
    (h : ∀ z ∈ Ioo l r, z ∉ rootsOf φ G) {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    Agree G (extend φ x) (extend φ y) := by
  intro p hp
  rw [extend_eval, extend_eval]
  by_cases he : p.map φ = 0
  · simp [he, Same]
  have hn (z) (hz : z ∈ Ioo l r) : (p.map φ).eval z ≠ 0 :=
    fun hz0 ↦ h z hz (mem_rootsOf.mpr ⟨p, hp, he, hz0⟩)
  have one_way (a b : ℝ) (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (hab : a ≤ b) :
      Same ((p.map φ).eval a) ((p.map φ).eval b) := by
    have hsub : Icc a b ⊆ Ioo l r := Icc_subset_Ioo ha.1 hb.2
    have hne : 0 ∉ (fun z ↦ (p.map φ).eval z) '' Icc a b := by
      rintro ⟨z, hz, hz0⟩
      exact hn z (hsub hz) hz0
    have h₁ := mt (@intermediate_value_Icc ℝ _ _ _ _ ℝ _ _ _ a b hab _
      (p.map φ).continuous.continuousOn 0) hne
    have h₂ := mt (@intermediate_value_Icc' ℝ _ _ _ _ ℝ _ _ _ a b hab _
      (p.map φ).continuous.continuousOn 0) hne
    simp only [mem_Icc, Same] at *
    grind
  rcases le_total x y with hxy|hyx
  · exact one_way x y hx hy hxy
  · exact (one_way y x hy hx hyx).symm

abbrev window := Icc (-1 : ℝ) 1

def cuts (φ : R →+* ℝ) (G : Finset R[X]) : Finset ℝ :=
  insert (-1) (insert 1 (rootsOf φ G))

/-- Find adjacent cuts surrounding a point in the window. -/
theorem gap {S : Finset ℝ} (hL : -1 ∈ S) (hR : 1 ∈ S) {x : ℝ} (hx : x ∈ window)
    (h : x ∉ S) : ∃ l ∈ S, ∃ r ∈ S, -1 ≤ l ∧ r ≤ 1 ∧ x ∈ Ioo l r ∧
      ∀ z ∈ Ioo l r, z ∉ S := by
  have hxl : -1 < x := lt_of_le_of_ne hx.1 (fun e ↦ h (e ▸ hL))
  have hxr : x < 1 := lt_of_le_of_ne hx.2 (fun e ↦ h (e.symm ▸ hR))
  obtain ⟨l, hl, hl'⟩ := Finset.exists_max_image (S.filter (· < x)) id
    ⟨_, Finset.mem_filter.mpr ⟨hL, hxl⟩⟩
  obtain ⟨r, hr, hr'⟩ := Finset.exists_min_image (S.filter (x < ·)) id
    ⟨_, Finset.mem_filter.mpr ⟨hR, hxr⟩⟩
  simp only [Finset.mem_filter, id_eq] at hl hr hl' hr'
  refine ⟨l, hl.1, r, hr.1, hl' _ ⟨hL, hxl⟩, hr' _ ⟨hR, hxr⟩, ⟨hl.2, hr.2⟩, ?_⟩
  intro z hz hs
  rcases lt_trichotomy z x with ha|rfl|ha
  · exact hz.1.not_ge (hl' z ⟨hs, ha⟩)
  · exact h hs
  · exact hz.2.not_ge (hr' z ⟨hs, ha⟩)

def samples (φ : R →+* ℝ) (G : Finset R[X]) : Finset ℝ :=
  let S := cuts φ G
  (S ∪ (S ×ˢ S).image (fun z ↦ (z.1 + z.2) / 2)).filter (· ∈ window)

theorem sample_mem {G : Finset R[X]} {x : ℝ} (hx : x ∈ samples φ G) : x ∈ window :=
  (Finset.mem_filter.mp hx).2

theorem sample_agrees (φ : R →+* ℝ) (G : Finset R[X]) {x : ℝ} (hx : x ∈ window) :
    ∃ y ∈ samples φ G, Agree G (extend φ x) (extend φ y) := by
  by_cases h : x ∈ cuts φ G
  · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h, hx⟩, fun _ _ ↦ .refl _⟩
  obtain ⟨l, hl, r, hr, hL, hR, hx', he⟩ := gap (by simp [cuts]) (by simp [cuts]) hx h
  have hlr := hx'.1.trans hx'.2
  have hm : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
  refine ⟨(l + r) / 2, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, ?_⟩, no_cut ?_ hx' hm⟩
  · exact Finset.mem_image.mpr ⟨(l, r), Finset.mem_product.mpr ⟨hl, hr⟩, rfl⟩
  · exact ⟨hL.trans hm.1.le, hm.2.le.trans hR⟩
  · exact fun z hz hroot ↦ he z hz (by simp [cuts, hroot])

end
end VibeMath.Algebraic
