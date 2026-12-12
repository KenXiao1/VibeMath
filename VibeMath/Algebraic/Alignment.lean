module

public import VibeMath.Algebraic.Intervals

/-!
# Lifting a sign diagram by one polynomial

The old family contains the derivative. Between successive cuts its sign is
constant. If the new polynomial agrees at the cuts, the two sign diagrams can
be aligned by matching at most one extra root inside each gap.
-/

@[expose] public section
namespace VibeMath.Algebraic
noncomputable section
open Polynomial Set

variable {R : Type*} [CommRing R] {G : Finset R[X]} {φ ψ : R →+* ℝ}
  {p : R[X]} {e : ℝ ≃o ℝ}

structure Aligned (G : Finset R[X]) (φ ψ : R →+* ℝ) (e : ℝ ≃o ℝ) : Prop where
  low : e (-1) = -1
  high : e 1 = 1
  signs : ∀ x ∈ window, Agree G (extend φ x) (extend ψ (e x))

lemma Aligned.mem (h : Aligned G φ ψ e) {x : ℝ} (hx : x ∈ window) : e x ∈ window :=
  ⟨h.low.symm.trans_le (e.monotone hx.1), (e.monotone hx.2).trans_eq h.high⟩

structure Ready (G : Finset R[X]) (φ ψ : R →+* ℝ) (e : ℝ ≃o ℝ) (p : R[X]) : Prop
    extends Aligned G φ ψ e where
  at_cut : ∀ x ∈ window, x ∈ cuts φ G → Same (extend φ x p) (extend ψ (e x) p)

def fiber (φ : R →+* ℝ) (p : R[X]) (x : ℝ) : ℝ := extend φ x p

theorem fiber_continuous (φ : R →+* ℝ) (p : R[X]) : Continuous (fiber φ p) := by
  simp only [show fiber φ p = fun x ↦ (p.map φ).eval x from funext fun x ↦ extend_eval φ x p]
  exact (p.map φ).continuous

private lemma secant (φ : R →+* ℝ) (p : R[X]) {x y : ℝ} (hxy : x < y) :
    ∃ t ∈ Ioo x y, Same (fiber φ p y - fiber φ p x) (extend φ t (derivative p)) := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope _ hxy (p.map φ).continuous.continuousOn
    (p.map φ).differentiable.differentiableOn
  rw [Polynomial.deriv, derivative_map] at he
  refine ⟨t, ht, ?_⟩
  rw [fiber, fiber, extend_eval, extend_eval, extend_eval, he]
  exact (Same.div_pos_right _ (sub_pos.mpr hxy)).symm

theorem Aligned.parallel (h : Aligned G φ ψ e) (hd : derivative p ∈ G)
    {l r : ℝ} (hl : -1 ≤ l) (hr : r ≤ 1) (hg : ∀ z ∈ Ioo l r, z ∉ cuts φ G) :
    ParallelSigns (fiber φ p) (fiber ψ p ∘ e) l r := by
  intro a b c d ha hab hb hc hcd hd'
  obtain ⟨x, hx, h₁⟩ := secant φ p hab
  obtain ⟨y, hy, h₂⟩ := secant ψ p (e.strictMono hcd)
  have hx' : x ∈ Ioo l r := Ioo_subset_Ioo ha hb hx
  have hy' : e.symm y ∈ Ioo l r :=
    Ioo_subset_Ioo hc hd' ⟨e.lt_symm_apply.mpr hy.1, e.symm_apply_lt.mpr hy.2⟩
  have hfree : ∀ z ∈ Ioo l r, z ∉ rootsOf φ G :=
    fun z hz hroot ↦ hg z hz (by simp [cuts, hroot])
  have hi := no_cut hfree hx' hy' _ hd
  have hj := h.signs _ ⟨hl.trans hy'.1.le, hy'.2.le.trans hr⟩ _ hd
  rw [e.apply_symm_apply] at hj
  exact h₁.trans (hi.trans (hj.trans h₂.symm))

private lemma around {x : ℝ} (hx : x ∈ window) (hn : x ∉ cuts φ G) :
    ∃ l ∈ cuts φ G, ∃ r ∈ cuts φ G, l ∈ window ∧ r ∈ window ∧ x ∈ Ioo l r ∧
      ∀ z ∈ Ioo l r, z ∉ cuts φ G := by
  obtain ⟨l, hl, r, hr, hL, hR, hx', he⟩ := gap (by simp [cuts]) (by simp [cuts]) hx hn
  exact ⟨l, hl, r, hr, ⟨hL, hx'.1.le.trans hx.2⟩, ⟨hx.1.trans hx'.2.le, hR⟩, hx', he⟩

private lemma Ready.reparametrize (h : Ready G φ ψ e p) {l r : ℝ} (hl : -1 ≤ l)
    (hr : r ≤ 1) (hg : ∀ z ∈ Ioo l r, z ∉ cuts φ G)
    (g : ℝ ≃o ℝ) (hf : ∀ z ∉ Ioo l r, g z = z) : Ready G φ ψ (g.trans e) p := by
  have gl : g l = l := hf _ (by simp)
  have gr : g r = r := hf _ (by simp)
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · exact (congrArg e (hf (-1) (fun hz ↦ hl.not_gt hz.1))).trans h.low
    · exact (congrArg e (hf 1 (fun hz ↦ hr.not_gt hz.2))).trans h.high
    · intro x hx
      change Agree G (extend φ x) (extend ψ (e (g x)))
      by_cases hi : x ∈ Ioo l r
      · have hx' : g x ∈ Ioo l r := ⟨gl.symm.trans_lt (g.strictMono hi.1),
          (g.strictMono hi.2).trans_eq gr⟩
        refine (no_cut ?_ hi hx').trans (h.signs _ ⟨hl.trans hx'.1.le, hx'.2.le.trans hr⟩)
        exact fun z hz hroot ↦ hg z hz (by simp [cuts, hroot])
      · rw [hf _ hi]
        exact h.signs x hx
  · intro x hx hc
    rw [OrderIso.trans_apply, hf _ (fun hz ↦ hg x hz hc)]
    exact h.at_cut x hx hc

/-- Match a finite set of roots by changes of parameter supported inside gaps. -/
private theorem match_many (h : Ready G φ ψ e p) (hd : derivative p ∈ G) (S : Finset ℝ) :
    ∃ f : ℝ ≃o ℝ, Ready G φ ψ f p ∧
      ∀ z ∈ S, z ∈ window → fiber φ p z = 0 → fiber ψ p (f z) = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨e, h, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨f, hf, hs⟩ := ih
    by_cases hdone : x ∈ window → fiber φ p x = 0 → fiber ψ p (f x) = 0
    · refine ⟨f, hf, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hdone
      · exact hs z hz
    push Not at hdone
    obtain ⟨hx, hu, hv⟩ := hdone
    have hn : x ∉ cuts φ G := fun hc ↦ hv ((hf.at_cut _ hx hc).zero.mp hu)
    obtain ⟨l, hl, r, hr, hL, hR, hi, hg⟩ := around hx hn
    have hp := hf.parallel hd hL.1 hR.2 hg
    obtain ⟨y, hy, he, huniq⟩ := hp.match_root ((fiber_continuous ψ p).comp f.continuous)
      (hf.at_cut _ hL hl) (hf.at_cut _ hR hr) hi hu hv
    obtain ⟨g, hgy, hfix⟩ := move_in_gap hi hy
    refine ⟨g.trans f, hf.reparametrize hL.1 hR.2 hg g hfix, ?_⟩
    intro z hz hzw hz0
    rw [OrderIso.trans_apply]
    by_cases e : z = x
    · rw [e, hgy]
      exact he
    · rw [hfix z (fun him ↦ e (huniq z him hz0))]
      exact hs z ((Finset.mem_insert.mp hz).resolve_left e) hzw hz0

theorem Ready.lift [DecidableEq R[X]] (h : Ready G φ ψ e p) (hd : derivative p ∈ G) :
    ∃ f : ℝ ≃o ℝ, Aligned (insert p G) φ ψ f := by
  obtain ⟨f, hf, hs⟩ := match_many h hd (p.map φ).roots.toFinset
  refine ⟨f, hf.low, hf.high, ?_⟩
  intro x hx q hq
  rcases Finset.mem_insert.mp hq with heq|hq
  · subst q
    by_cases hc : x ∈ cuts φ G
    · exact hf.at_cut x hx hc
    obtain ⟨l, hl, r, hr, hL, hR, hi, hg⟩ := around hx hc
    have hp := hf.parallel hd hL.1 hR.2 hg
    apply hp.same (fiber_continuous φ p) (hf.at_cut _ hL hl) (hf.at_cut _ hR hr) hi
    intro y hy hy0
    have hyw : y ∈ window := ⟨hL.1.trans hy.1.le, hy.2.le.trans hR.2⟩
    by_cases hn : p.map φ = 0
    · have hzero (z) : fiber φ p z = 0 := by simp [fiber, extend_eval, hn]
      have hz := (hf.at_cut l hL hl).zero.mp (hzero l)
      have he := hp l y l y le_rfl hy.1 hy.2.le le_rfl hy.1 hy.2.le
      have hh := he.zero.mp (by rw [hzero, hzero, sub_self])
      exact (sub_eq_zero.mp hh).trans hz
    · apply hs y _ hyw hy0
      rw [Multiset.mem_toFinset, mem_roots hn, IsRoot, ← extend_eval]
      exact hy0
  · exact hf.signs x hx q hq

end
end VibeMath.Algebraic
