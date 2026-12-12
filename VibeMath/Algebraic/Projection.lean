module

public import VibeMath.Algebraic.Remainders

/-!
# Finite projection of sign tests in a closed interval

Remove one polynomial of highest degree, adding its derivative and lower-degree
pseudo-remainders. Degree and the number of remaining polynomials of that degree
decrease lexicographically. Matching the projected signs suffices to lift the
whole sign diagram, including equalities and specializations of lower degree.
-/

@[expose] public section
namespace VibeMath.Algebraic
noncomputable section
open Polynomial Set

variable {R : Type*} [CommRing R] [DecidableEq R]
  {φ ψ : R →+* ℝ} {G : Finset R[X]} {n k : ℕ} {p : R[X]}

namespace Projection

def top (n : ℕ) (G : Finset R[X]) := G.filter fun q ↦ q.natDegree = n

def rest (p : R[X]) (G : Finset R[X]) := insert (derivative p) (G.erase p)

def next (p : R[X]) (G : Finset R[X]) := rest p G ∪ reductions p (rest p G)

private lemma rest_le (hg : ∀ q ∈ G, q.natDegree ≤ n + 1)
    (hp : p ∈ top (n + 1) G) {q : R[X]} (hq : q ∈ rest p G) :
    q.natDegree ≤ n + 1 ∧ (q.natDegree = n + 1 → q ∈ G.erase p) := by
  rcases Finset.mem_insert.mp hq with eq|hq
  · subst q
    have hd := (Finset.mem_filter.mp hp).2
    have hlt := natDegree_derivative_lt (show p.natDegree ≠ 0 from by omega)
    exact ⟨by omega, by omega⟩
  · exact ⟨hg _ (Finset.mem_of_mem_erase hq), fun _ ↦ hq⟩

private lemma next_le (hg : ∀ q ∈ G, q.natDegree ≤ n + 1)
    (hp : p ∈ top (n + 1) G) (hk : (top (n + 1) G).card ≤ k + 1) :
    (∀ q ∈ next p G, q.natDegree ≤ n + 1) ∧ (top (n + 1) (next p G)).card ≤ k := by
  have hr : ∀ r ∈ reductions p (rest p G), r.natDegree < n + 1 :=
    fun _ hr ↦ reductions_lt (fun _ h ↦ (rest_le hg hp h).1) hr
  have hsub : top (n + 1) (next p G) ⊆ (top (n + 1) G).erase p := by
    intro q hq
    obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
    rcases Finset.mem_union.mp hq with h|h
    · obtain ⟨hne, hg'⟩ := Finset.mem_erase.mp ((rest_le hg hp h).2 hd)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hg', hd⟩⟩
    · exact False.elim ((hr q h).ne hd)
  refine ⟨?_, (Finset.card_le_card hsub).trans ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · exact (rest_le hg hp h).1
    · exact (hr q h).le
  · rw [Finset.card_erase_of_mem hp]
    omega

/-- Explicit fuel bounds for the inner pass and the outer degree recursion. -/
def projectAux (n k : ℕ) (G : Finset R[X]) : Finset R :=
  match n, k with
  | 0, _ => G.image (fun q ↦ q.coeff 0)
  | n + 1, 0 => projectAux n G.card G
  | n + 1, k + 1 =>
    if h : (top (n + 1) G).Nonempty then
      let p := h.choose
      baseTests p (rest p G) ∪ projectAux (n + 1) k (next p G)
    else projectAux n G.card G
termination_by (n, k)

omit [DecidableEq R] in
private theorem lower_bound (hg : ∀ q ∈ G, q.natDegree ≤ n + 1)
    (he : ¬ (top (n + 1) G).Nonempty) : ∀ q ∈ G, q.natDegree ≤ n := by
  intro q hq
  have hne : q.natDegree ≠ n + 1 := fun hd ↦ he ⟨q, Finset.mem_filter.mpr ⟨hq, hd⟩⟩
  exact Nat.le_of_lt_succ ((hg q hq).lt_of_ne hne)

private theorem projectAux_spec (n k : ℕ) (G : Finset R[X])
    (hg : ∀ q ∈ G, q.natDegree ≤ n) (hk : (top n G).card ≤ k)
    (ha : Agree (projectAux n k G) φ ψ) :
    ∃ e : ℝ ≃o ℝ, Aligned G φ ψ e := by
  induction n generalizing k G with
  | zero =>
    rw [projectAux] at ha
    refine ⟨OrderIso.refl ℝ, rfl, rfl, ?_⟩
    intro x _ p hp
    have he := ha _ (Finset.mem_image_of_mem (fun q : R[X] ↦ q.coeff 0) hp)
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hg p hp)), extend_C, extend_C]
    exact he
  | succ n ih =>
    induction k generalizing G with
    | zero =>
      have he : ¬(top (n + 1) G).Nonempty := fun h ↦ (Finset.card_pos.mpr h).not_ge hk
      rw [projectAux] at ha
      exact ih G.card G (lower_bound hg he) (Finset.card_filter_le _ _) ha
    | succ k inner =>
      rw [projectAux] at ha
      split at ha
      · rename_i h
        let p := h.choose
        have hp : p ∈ top (n + 1) G := h.choose_spec
        obtain ⟨hb, hc⟩ := next_le hg hp hk
        obtain ⟨e, he⟩ := inner (next p G) hb hc ha.right
        have ht : Ready (rest p G) φ ψ e p := ready_of_reductions he ha.left
        obtain ⟨f, hf⟩ := ht.lift (Finset.mem_insert_self _ _)
        refine ⟨f, hf.low, hf.high, fun x hx ↦ (hf.signs x hx).mono ?_⟩
        intro q hq
        by_cases heq : q = p
        · exact Finset.mem_insert.mpr (.inl heq)
        · exact Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hq⟩))
      · rename_i h
        exact ih G.card G (lower_bound hg h) (Finset.card_filter_le _ _) ha

end Projection

open Projection

/-- Tests on the coefficient ring only, eliminating one bounded variable. -/
def project (G : Finset R[X]) : Finset R :=
  projectAux (G.sup natDegree) G.card G

theorem project_spec (ha : Agree (project G) φ ψ) :
    ∃ e : ℝ ≃o ℝ, Aligned G φ ψ e :=
  projectAux_spec _ _ _ (fun _ h ↦ Finset.le_sup h) (Finset.card_filter_le _ _) ha

/-- Lift to one of finitely many real roots or interval midpoints. -/
theorem lift_sample (ha : Agree (project G) φ ψ) {x : ℝ} (hx : x ∈ window) :
    ∃ y ∈ samples ψ G, Agree G (extend φ x) (extend ψ y) := by
  obtain ⟨e, he⟩ := project_spec ha
  obtain ⟨y, hy, ha'⟩ := sample_agrees ψ G (he.mem hx)
  exact ⟨y, hy, (he.signs x hx).trans ha'⟩

end
end VibeMath.Algebraic
