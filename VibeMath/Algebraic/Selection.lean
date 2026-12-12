module

public import VibeMath.Algebraic.Projection

/-!
# Attained minima with two bounded parameters

The polynomial tower adjoins the value first, then the two rectangle
coordinates. An attained least feasible value must be a real root of a
nonzero projected polynomial. Lift twice using finite closed-interval samples.
-/

@[expose] public section
namespace VibeMath.Algebraic
noncomputable section
open Polynomial Set

variable {R : Type*} [CommRing R] {φ : R →+* ℝ}

theorem smaller_sample {G : Finset R[X]} {x : ℝ} (hx : x ∉ rootsOf φ G) :
    ∃ y < x, Agree G (extend φ x) (extend φ y) := by
  have ho : IsOpen (↑(rootsOf φ G) : Set ℝ)ᶜ := (rootsOf φ G).finite_toSet.isClosed.isOpen_compl
  obtain ⟨l, r, hi, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  obtain ⟨y, hl, hy⟩ := exists_between hi.1
  exact ⟨y, hy, no_cut (fun _ h ↦ hs h) hi ⟨hl, hy.trans hi.2⟩⟩

abbrev Tower (R : Type*) [CommRing R] := Polynomial (Polynomial (Polynomial R))

/-- A proposed bound and a pair of coordinates in the closed square. -/
structure Point where
  v : ℝ
  q : window
  u : window
deriving DecidableEq

def atPoint (φ : R →+* ℝ) (z : Point) : Tower R →+* ℝ :=
  extend (extend (extend φ z.v) z.q) z.u

def boundedSamples (φ : R →+* ℝ) (G : Finset R[X]) : Finset window :=
  (samples φ G).attach.image fun x ↦ ⟨x.val, sample_mem x.property⟩

theorem mem_boundedSamples {G : Finset R[X]} {x : ℝ} (hx : x ∈ samples φ G) :
    (⟨x, sample_mem hx⟩ : window) ∈ boundedSamples φ G :=
  Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩

variable [DecidableEq R]

def liftAt (φ : R →+* ℝ) (G : Finset (Tower R)) (v : ℝ) : Finset Point :=
  (boundedSamples (extend φ v) (project G)).biUnion fun q ↦
    (boundedSamples (extend (extend φ v) q) G).image fun u ↦ ⟨v, q, u⟩

/-- A finite list obtained solely from polynomial coefficients, arithmetic,
comparisons, and univariate real roots. -/
def candidates (φ : R →+* ℝ) (G : Finset (Tower R)) : Finset Point :=
  (rootsOf φ (project (project G))).biUnion (liftAt φ G)

theorem liftAt_spec {G : Finset (Tower R)} {z : Point} {v : ℝ}
    (ha : Agree (project (project G)) (extend φ z.v) (extend φ v)) :
    ∃ w ∈ liftAt φ G v, w.v = v ∧ Agree G (atPoint φ z) (atPoint φ w) := by
  obtain ⟨q, hq, he⟩ := lift_sample ha z.q.property
  obtain ⟨u, hu, hf⟩ := lift_sample he z.u.property
  refine ⟨⟨v, ⟨q, sample_mem hq⟩, ⟨u, sample_mem hu⟩⟩, ?_, rfl, hf⟩
  exact Finset.mem_biUnion.mpr ⟨_, mem_boundedSamples hq,
    Finset.mem_image.mpr ⟨_, mem_boundedSamples hu, rfl⟩⟩

/-- An attained minimum of a predicate decided by signs is represented exactly.
This includes minima that occur only at equalities. -/
theorem minimum_sample (φ : R →+* ℝ) (G : Finset (Tower R)) (P : Point → Prop)
    (ht : ∀ z w, Agree G (atPoint φ z) (atPoint φ w) → P z → P w)
    (z : Point) (hz : P z) (hm : ∀ w, P w → z.v ≤ w.v) :
    ∃ w ∈ candidates φ G, w.v = z.v ∧ P w := by
  have hr : z.v ∈ rootsOf φ (project (project G)) := by
    by_contra hn
    obtain ⟨v, hv, ha⟩ := smaller_sample hn
    obtain ⟨w, _, he, hw⟩ := liftAt_spec ha
    exact hv.not_ge ((hm w (ht z w hw hz)).trans_eq he)
  obtain ⟨w, hw, he, ha⟩ := liftAt_spec (φ := φ) (G := G) (z := z) (v := z.v)
    (fun _ _ ↦ .refl _)
  exact ⟨w, Finset.mem_biUnion.mpr ⟨_, hr, hw⟩, he, ht z w ha hz⟩

end
end VibeMath.Algebraic
