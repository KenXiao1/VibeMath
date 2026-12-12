module

public import VibeMath.Algebraic.Signs

/-!
# Matching a root inside a gap

Inside an interval with constant derivative sign, a new polynomial has at most
one root unless it is constant. A change of parameter within that interval
matches the new roots without disturbing signs of the earlier polynomials.
-/

@[expose] public section
namespace VibeMath.Algebraic
noncomputable section
open Set

private def intervalIso {l r : ℝ} (h : l < r) : ℝ ≃o Ioo l r := by
  let a := (r - l) / 2
  let b := (r + l) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hl : l = a * (-1) + b := by dsimp [a, b]; ring
  have hr : r = a * 1 + b := by dsimp [a, b]; ring
  let f : Ioo (-1 : ℝ) 1 → Ioo l r := fun x ↦
    ⟨a * x.val + b, by
      rw [mem_Ioo, hl, hr]
      exact ⟨add_lt_add_left (mul_lt_mul_of_pos_left x.property.1 ha) _,
        add_lt_add_left (mul_lt_mul_of_pos_left x.property.2 ha) _⟩⟩
  have hm : StrictMono f := fun x y hxy ↦
    add_lt_add_left (mul_lt_mul_of_pos_left (show x.val < y.val from hxy) ha) b
  have hs : Function.Surjective f := by
    intro y
    have hc : (y.val - b) / a ∈ Ioo (-1 : ℝ) 1 := by
      rw [mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
      constructor <;> linarith [y.property.1, y.property.2]
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    change a * ((y.val - b) / a) + b = y.val
    field_simp
    ring
  exact (orderIsoIooNegOneOne ℝ).trans (hm.orderIsoOfSurjective _ hs)

theorem move_in_gap {l r x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    ∃ g : ℝ ≃o ℝ, g x = y ∧ ∀ z ∉ Ioo l r, g z = z := by
  let e := intervalIso (hx.1.trans hx.2)
  let k := e.symm.trans ((OrderIso.addRight (e.symm ⟨y, hy⟩ - e.symm ⟨x, hx⟩)).trans e)
  have hk : k ⟨x, hx⟩ = ⟨y, hy⟩ := by
    change e (e.symm ⟨x, hx⟩ + (e.symm ⟨y, hy⟩ - e.symm ⟨x, hx⟩)) = _
    rw [add_sub_cancel, e.apply_symm_apply]
  let f (z : ℝ) := if h : z ∈ Ioo l r then (k ⟨z, h⟩).val else z
  have hm : StrictMono f := by
    intro u v huv
    unfold f
    split_ifs with hu hv hv
    · exact k.strictMono (show (⟨u, hu⟩ : Ioo l r) < ⟨v, hv⟩ from huv)
    · have := (k ⟨u, hu⟩).property
      simp only [mem_Ioo] at *
      grind
    · have := (k ⟨v, hv⟩).property
      simp only [mem_Ioo] at *
      grind
    · exact huv
  have hs : Function.Surjective f := by
    intro z
    by_cases hz : z ∈ Ioo l r
    · obtain ⟨w, hw⟩ := k.surjective ⟨z, hz⟩
      exact ⟨w.val, by rw [show f w.val = (k w).val from dif_pos w.property, hw]⟩
    · exact ⟨z, dif_neg hz⟩
  refine ⟨hm.orderIsoOfSurjective f hs, ?_, ?_⟩
  · change f x = y
    exact (dif_pos hx).trans (congrArg Subtype.val hk)
  · intro z hz
    change f z = z
    exact dif_neg hz

/-- All secants in the two intervals have matching signs, including horizontal ones. -/
def ParallelSigns (u v : ℝ → ℝ) (l r : ℝ) :=
  ∀ a b c d : ℝ, l ≤ a → a < b → b ≤ r → l ≤ c → c < d → d ≤ r →
    Same (u b - u a) (v d - v c)

variable {u v : ℝ → ℝ} {l r x : ℝ}

private theorem crossing (hu : Continuous u) {a b : ℝ} (hab : a < b)
    (hs : u a < 0 ∧ 0 < u b ∨ u b < 0 ∧ 0 < u a) :
    ∃ y ∈ Ioo a b, u y = 0 := by
  rcases hs with h|h
  · exact intermediate_value_Ioo hab.le hu.continuousOn h
  · exact intermediate_value_Ioo' hab.le hu.continuousOn h

theorem ParallelSigns.match_root (hs : ParallelSigns u v l r)
    (hv : Continuous v) (hl : Same (u l) (v l)) (hr : Same (u r) (v r))
    (hx : x ∈ Ioo l r) (hu0 : u x = 0) (hv0 : v x ≠ 0) :
    ∃ y ∈ Ioo l r, v y = 0 ∧ ∀ z ∈ Ioo l r, u z = 0 → z = x := by
  obtain ⟨ha, hb⟩ := hx
  have h₁ := hs l x l x le_rfl ha hb.le le_rfl ha hb.le
  have h₂ := hs x r l x ha.le hb le_rfl le_rfl ha hb.le
  have ho : v l < 0 ∧ 0 < v r ∨ v r < 0 ∧ 0 < v l := by
    unfold Same at *
    grind
  obtain ⟨y, hy, hy0⟩ := crossing hv (ha.trans hb) ho
  refine ⟨y, hy, hy0, ?_⟩
  rintro z ⟨hz, hz'⟩ hz0
  rcases lt_trichotomy z x with h|h|h
  · have hh := hs z x l x hz.le h hb.le le_rfl ha hb.le
    unfold Same at *
    grind
  · exact h
  · have hh := hs x z l x ha.le h hz'.le le_rfl ha hb.le
    unfold Same at *
    grind

theorem ParallelSigns.same (hs : ParallelSigns u v l r)
    (hu : Continuous u) (hl : Same (u l) (v l)) (hr : Same (u r) (v r))
    (hx : x ∈ Ioo l r) (hz : ∀ y ∈ Ioo l r, u y = 0 → v y = 0) :
    Same (u x) (v x) := by
  obtain ⟨ha, hb⟩ := hx
  by_contra h
  have h₀ : u x ≠ 0 := by
    intro he
    have := hz x ⟨ha, hb⟩ he
    unfold Same at h
    grind
  have hn₁ : ¬(u l < 0 ∧ 0 < u x ∨ u x < 0 ∧ 0 < u l) := by
    intro hop
    obtain ⟨y, ⟨hy, hy'⟩, hy0⟩ := crossing hu ha hop
    have hev := hz y ⟨hy, hy'.trans hb⟩ hy0
    have hc := hs y x y x hy.le hy' hb.le hy.le hy' hb.le
    rw [hy0, hev, sub_zero, sub_zero] at hc
    exact h hc
  have hn₂ : ¬(u x < 0 ∧ 0 < u r ∨ u r < 0 ∧ 0 < u x) := by
    intro hop
    obtain ⟨y, ⟨hy, hy'⟩, hy0⟩ := crossing hu hb hop
    have hev := hz y ⟨ha.trans hy, hy'⟩ hy0
    have hc := hs x y x y ha.le hy hy'.le ha.le hy hy'.le
    rw [hy0, hev, zero_sub, zero_sub] at hc
    exact h (by simpa using hc.neg)
  have h₁ := hs l x l x le_rfl ha hb.le le_rfl ha hb.le
  have h₂ := hs x r l x ha.le hb le_rfl le_rfl ha hb.le
  have h₃ := hs l x x r le_rfl ha hb.le ha.le hb le_rfl
  unfold Same at *
  grind

end
end VibeMath.Algebraic
