module

public import VibeMath.Algebraic.Alignment

/-!
# Recovering signs at a root by polynomial arithmetic

Pseudo-division works over the entire polynomial coefficient ring. We include
each possible positive-degree truncation, so a vanishing leading coefficient
after specialization causes no loss of information.
-/

@[expose] public section
namespace VibeMath.Algebraic
noncomputable section
open Polynomial

variable {R : Type*} [CommRing R] {φ ψ : R →+* ℝ} {x y : ℝ} {p q : R[X]}

def remainder (p q : R[X]) : R[X] :=
  if _h : 0 < q.natDegree ∧ q.natDegree ≤ p.natDegree then
    remainder (q.cancelLeads p) q
  else p
termination_by p.natDegree
decreasing_by
  exact natDegree_cancelLeads_lt_of_natDegree_le_natDegree _h.2 (_h.1.trans_le _h.2)

theorem remainder_lt (p q : R[X]) (h : 0 < q.natDegree) :
    (remainder p q).natDegree < q.natDegree := by
  rw [remainder]
  split
  · exact remainder_lt _ _ h
  · omega
termination_by p.natDegree
decreasing_by
  rename_i hr
  exact natDegree_cancelLeads_lt_of_natDegree_le_natDegree hr.2 (hr.1.trans_le hr.2)

private lemma step_value (hle : q.natDegree ≤ p.natDegree) (h : extend φ x q = 0) :
    extend φ x (q.cancelLeads p) = φ q.leadingCoeff * extend φ x p := by
  simp [cancelLeads, Nat.sub_eq_zero_of_le hle, h]

theorem remainder_sign (p : R[X]) (ha : extend φ x q = 0) (hb : extend ψ y q = 0)
    (hs : Same (φ q.leadingCoeff) (ψ q.leadingCoeff)) (hn : φ q.leadingCoeff ≠ 0)
    (he : Same (extend φ x (remainder p q)) (extend ψ y (remainder p q))) :
    Same (extend φ x p) (extend ψ y p) := by
  rw [remainder] at he
  split at he
  · rename_i h
    have hi := remainder_sign (q.cancelLeads p) ha hb hs hn he
    rw [step_value h.2 ha, step_value h.2 hb] at hi
    exact hs.cancel_left hn hi
  · exact he
termination_by p.natDegree
decreasing_by
  rename_i h
  exact natDegree_cancelLeads_lt_of_natDegree_le_natDegree h.2 (h.1.trans_le h.2)

variable [DecidableEq R]

def versions (q : R[X]) : Finset R[X] :=
  if _h : 0 < q.natDegree then insert q (versions q.eraseLead) else ∅
termination_by q.natDegree
decreasing_by exact (eraseLead_natDegree_le q).trans_lt (by omega)

lemma version_degree {r q : R[X]} (hr : r ∈ versions q) :
    0 < r.natDegree ∧ r.natDegree ≤ q.natDegree := by
  rw [versions] at hr
  split at hr
  · rename_i h
    rcases Finset.mem_insert.mp hr with hq|hr
    · exact hq.symm ▸ ⟨h, le_rfl⟩
    · obtain ⟨hp, hle⟩ := version_degree hr
      exact ⟨hp, hle.trans (q.eraseLead_natDegree_le.trans (Nat.sub_le _ _))⟩
  · simp at hr
termination_by q.natDegree
decreasing_by exact (eraseLead_natDegree_le q).trans_lt (by omega)

omit [DecidableEq R] in
private lemma erase_map (q : R[X]) (h : φ q.leadingCoeff = 0) :
    q.eraseLead.map φ = q.map φ := by
  rw [← self_sub_C_mul_X_pow]
  simp [h, -self_sub_C_mul_X_pow]

theorem usable_version (q : R[X]) (hn : q.map φ ≠ 0)
    (ha : extend φ x q = 0) (hb : extend ψ y q = 0)
    (hs : Agree ((versions q).image leadingCoeff) φ ψ) :
    ∃ r ∈ versions q, φ r.leadingCoeff ≠ 0 ∧ extend φ x r = 0 ∧ extend ψ y r = 0 := by
  have hd : 0 < q.natDegree := by
    by_contra! he
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he)
    rw [hc, extend_C] at ha
    apply hn
    rw [hc, map_C, ha, map_zero]
  rw [versions, dif_pos hd] at hs ⊢
  by_cases h : φ q.leadingCoeff = 0
  · have h' := (hs _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))).zero.mp h
    have hx : extend φ x q.eraseLead = 0 := by
      rw [extend_eval, erase_map q h, ← extend_eval, ha]
    have hy : extend ψ y q.eraseLead = 0 := by
      rw [extend_eval, erase_map q h', ← extend_eval, hb]
    obtain ⟨r, hr, hv⟩ := usable_version q.eraseLead (by rwa [erase_map q h]) hx hy
      (hs.mono (Finset.image_subset_image (Finset.subset_insert _ _)))
    exact ⟨r, Finset.mem_insert_of_mem hr, hv⟩
  · exact ⟨q, Finset.mem_insert_self _ _, h, ha, hb⟩
termination_by q.natDegree
decreasing_by exact (eraseLead_natDegree_le q).trans_lt (by omega)

def leadingTests (G : Finset R[X]) : Finset R :=
  G.biUnion fun q ↦ (versions q).image leadingCoeff

def reductions (p : R[X]) (G : Finset R[X]) : Finset R[X] :=
  G.biUnion fun q ↦ (versions q).image fun r ↦ remainder p r

theorem reductions_lt {G : Finset R[X]} {n : ℕ} (h : ∀ q ∈ G, q.natDegree ≤ n)
    {r : R[X]} (hr : r ∈ reductions p G) : r.natDegree < n := by
  obtain ⟨q, hq, hs⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hp, hle⟩ := version_degree hv
  exact (remainder_lt _ _ hp).trans_le (hle.trans (h q hq))

def baseTests (p : R[X]) (G : Finset R[X]) : Finset R :=
  insert (p.eval (-1)) (insert (p.eval 1) (leadingTests G))

theorem ready_of_reductions {G : Finset R[X]} {e : ℝ ≃o ℝ}
    (h : Aligned (G ∪ reductions p G) φ ψ e) (hb : Agree (baseTests p G) φ ψ) :
    Ready G φ ψ e p := by
  refine ⟨⟨h.low, h.high, fun z hz ↦ (h.signs z hz).left⟩, ?_⟩
  intro z hz hc
  simp only [cuts, Finset.mem_insert] at hc
  rcases hc with rfl|rfl|hr
  · rw [h.low]
    have he := hb _ (Finset.mem_insert_self _ _)
    rw [← eval_map_apply, ← eval_map_apply (f := ψ)] at he
    simpa [extend_eval] using he
  · rw [h.high]
    have he := hb _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [← eval_map_apply, ← eval_map_apply (f := ψ)] at he
    simpa [extend_eval] using he
  obtain ⟨q, hq, hn, hq0⟩ := mem_rootsOf.mp hr
  have ha : extend φ z q = 0 := (extend_eval _ _ _).trans hq0
  have ha' := ((h.signs z hz).left q hq).zero.mp ha
  have hl : Agree ((versions q).image leadingCoeff) φ ψ := by
    intro t ht
    exact hb _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨q, hq, ht⟩)))
  obtain ⟨r, hv, hne, h₁, h₂⟩ := usable_version q hn ha ha' hl
  refine remainder_sign p h₁ h₂ (hl _ (Finset.mem_image_of_mem _ hv)) hne ?_
  exact (h.signs z hz).right _ (Finset.mem_biUnion.mpr
    ⟨q, hq, Finset.mem_image.mpr ⟨r, hv, rfl⟩⟩)

end
end VibeMath.Algebraic
