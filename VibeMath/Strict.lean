module

public import VibeMath.Reflect
public import VibeMath.Lower
public import VibeMath.Thin

/-!
# Every triangle beats the cutoff, and the disproof

Label the triangle so that `|CA| ≤ |CB| ≤ |AB|`, scale `|AB|` to `1`, and put `C = (x, h)`
over the base. Theorem `strict_lower` says one of the four packings (the reflection, the
glides at `B` and `C`, and the rotation at `B`) beats `cutoff`. With the thin-triangle bound
this rules out a worst triangle.
-/

@[expose] public section

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

lemma gram_dist (U V : Plane) : gram (U - V) (U - V) = dist U V ^ 2 := by
  rw [plane_dist_sq]
  simp only [gram, PiLp.sub_apply]
  ring

lemma gram_self_nonneg (U : Plane) : 0 ≤ gram U U := by
  unfold gram
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma lagrange (U V : Plane) : gram U U * gram V V = gram U V ^ 2 + cross U V ^ 2 := by
  unfold gram cross
  ring

/-- Relabel the vertices so that `|CA| ≤ |CB| ≤ |AB|`. -/
lemma normalize (T : Triangle) : ∃ A B C : Plane,
    T.closedInterior = frame A (B - A) (C - A) '' wedge ∧
    dist C A ≤ dist C B ∧ dist C B ≤ dist B A := by
  have r₀ : T.closedInterior =
      frame (T.points 0) (T.points 1 - T.points 0) (T.points 2 - T.points 0) '' wedge :=
    triangle_image T
  have r₁ := r₀.trans (wedge_cycle _ _ _)
  have r₂ := r₁.trans (wedge_cycle _ _ _)
  have r₃ := r₀.trans (wedge_swap _ _ _)
  have r₄ := r₁.trans (wedge_swap _ _ _)
  have r₅ := r₂.trans (wedge_swap _ _ _)
  have e₁ := dist_comm (T.points 0) (T.points 1)
  have e₂ := dist_comm (T.points 0) (T.points 2)
  have e₃ := dist_comm (T.points 1) (T.points 2)
  rcases le_total (dist (T.points 0) (T.points 1)) (dist (T.points 0) (T.points 2))
    with h1 | h1 <;>
  rcases le_total (dist (T.points 0) (T.points 2)) (dist (T.points 1) (T.points 2))
    with h2 | h2 <;>
  rcases le_total (dist (T.points 0) (T.points 1)) (dist (T.points 1) (T.points 2))
    with h3 | h3
  · exact ⟨_, _, _, r₁, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₁, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₃, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₂, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₅, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₀, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₄, by linarith, by linarith⟩
  · exact ⟨_, _, _, r₄, by linarith, by linarith⟩

/-- Every triangle has a packing covering more than `cutoff`. -/
theorem strict (T : Triangle) : ∃ p : Packing T, cutoff < coverage p := by
  obtain ⟨A, B, C, hT, hCA, hCB⟩ := normalize T
  have hq : cross (B - A) (C - A) ≠ 0 := by
    have h := jac_pos_of_image hT
    rw [jac_eq] at h
    exact abs_pos.mp h
  obtain ⟨G, hG⟩ : ∃ g, gram (B - A) (B - A) = g := ⟨_, rfl⟩
  obtain ⟨gA, hgA⟩ : ∃ g, gram (C - A) (C - A) = g := ⟨_, rfl⟩
  obtain ⟨gB, hgB⟩ : ∃ g, gram (C - B) (C - B) = g := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ g, gram (C - A) (B - A) = g := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ g, cross (B - A) (C - A) = g := ⟨_, rfl⟩
  rw [hq'] at hq
  have hL : G * gA = pr ^ 2 + q ^ 2 := by
    rw [← hG, ← hgA, ← hpr, ← hq', lagrange, gram_comm (B - A) (C - A)]
  have hBA : gB = gA - 2 * pr + G := by
    rw [← hG, ← hgA, ← hgB, ← hpr]
    simp only [gram, PiLp.sub_apply]
    ring
  have hGG : gram (A - B) (A - B) = G := by
    rw [← hG]
    simp only [gram, PiLp.sub_apply]
    ring
  have hAB : gram (A - B) (C - B) = G - pr := by
    rw [← hG, ← hpr]
    simp only [gram, PiLp.sub_apply]
    ring
  have hBC : gram (B - C) (B - C) = gB := by
    rw [← hgB]
    simp only [gram, PiLp.sub_apply]
    ring
  have hAC : gram (A - C) (A - C) = gA := by
    rw [← hgA]
    simp only [gram, PiLp.sub_apply]
    ring
  have hG0 : 0 ≤ G := hG ▸ gram_self_nonneg _
  have hgA0 : 0 ≤ gA := hgA ▸ gram_self_nonneg _
  have hq2 : 0 < q ^ 2 := lt_of_le_of_ne (sq_nonneg q) (Ne.symm (pow_ne_zero 2 hq))
  have hpos : 0 < G * gA := by
    rw [hL]
    linarith [sq_nonneg pr]
  have hGp : 0 < G := pos_of_mul_pos_left hpos hgA0
  have hgAp : 0 < gA := pos_of_mul_pos_right hpos hG0
  have hAB' : gA ≤ gB := by
    rw [← hgA, ← hgB, gram_dist, gram_dist]
    exact pow_le_pow_left₀ dist_nonneg hCA 2
  have hBB' : gB ≤ G := by
    rw [← hG, ← hgB, gram_dist, gram_dist]
    exact pow_le_pow_left₀ dist_nonneg hCB 2
  -- the shape parameters
  obtain ⟨x, hx⟩ : ∃ x, x = pr / G := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = |q| / G := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (gA / G) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (gB / G) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = gA / G := by
    rw [ha]
    exact Real.sq_sqrt (div_nonneg hgA0 hG0)
  have hb2 : b ^ 2 = gB / G := by
    rw [hb]
    exact Real.sq_sqrt (div_nonneg (hgA0.trans hAB') hG0)
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.sqrt_pos.mpr (div_pos hgAp hGp)
  have hab : a ≤ b := by
    rw [ha, hb]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hAB' hG0)
  have hb1 : b ≤ 1 := by
    rw [hb, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hGp).mpr hBB')
  have hb0 : 0 < b := ha0.trans_le hab
  have hgA' : gA = a ^ 2 * G := by
    rw [ha2]
    field_simp
  have hgB' : gB = b ^ 2 * G := by
    rw [hb2]
    field_simp
  have hxh : x ^ 2 + h ^ 2 = gA / G := by
    rw [hx, hh, div_pow, div_pow, sq_abs, ← add_div, ← hL,
      div_eq_div_iff (by positivity) hGp.ne']
    ring
  have hA : a ^ 2 = x ^ 2 + h ^ 2 := ha2.trans hxh.symm
  have hB : b ^ 2 = (1 - x) ^ 2 + h ^ 2 := by
    have e : (1 - x) ^ 2 + h ^ 2 = 1 - 2 * x + (x ^ 2 + h ^ 2) := by ring
    rw [e, hxh, hb2, hx, hBA]
    field_simp
    ring
  have hx' : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hGp]
    linarith
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg (by linarith) hG0
  have hh0 : 0 < h := by
    rw [hh]
    exact div_pos (abs_pos.mpr hq) hGp
  -- the rotation parameter `D = 2 cos (B / 2)`
  have hDb : 0 < (1 + b) ^ 2 - a ^ 2 := by
    have e : (1 + b) ^ 2 - a ^ 2 = (1 + b - a) * (1 + b + a) := by ring
    rw [e]
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨D, hD⟩ : ∃ D, D = Real.sqrt (((1 + b) ^ 2 - a ^ 2) / b) := ⟨_, rfl⟩
  have hD2 : D ^ 2 = ((1 + b) ^ 2 - a ^ 2) / b := by
    rw [hD]
    exact Real.sq_sqrt (div_nonneg hDb.le hb0.le)
  have hD0 : 0 < D := by
    rw [hD]
    exact Real.sqrt_pos.mpr (div_pos hDb hb0)
  obtain ⟨z, hz⟩ : ∃ z, z = D * b / (1 + b) ^ 2 := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by
    rw [hz]
    positivity
  have hz2 : z ^ 2 * (1 + b) ^ 4 = b * ((1 + b) ^ 2 - a ^ 2) := by
    rw [hz, div_pow, mul_pow, hD2]
    field_simp
  rcases strict_lower a b x h z ha0 hab hx' hh0 hA hB hz0 hz2 with h1 | h1 | h1 | h1
  · -- the reflection in a perpendicular of `AB`
    have e : x • (B - A) + ((C - A) - x • (B - A)) = C - A := by abel
    obtain ⟨p, hp⟩ := reflection_packing (o := A) (X := B - A) (Y := (C - A) - x • (B - A))
      hx0 hx' (by rw [hT, ← tent_frame, e]) (by
        rw [gram_sub_right, gram_smul_right, gram_comm (B - A) (C - A), hpr, hG, hx,
          div_mul_cancel₀ pr hGp.ne', sub_self])
    exact ⟨p, by rw [hp]; exact h1⟩
  · -- the glide at `B`
    obtain ⟨p, hp⟩ := glide_packing (V := B) (P := C) (Q := A) (r := 1 / b)
      (one_le_one_div hb0 hb1) (hT.trans (wedge_cycle A B C)) (by
        rw [hGG, hgB, hgB']
        field_simp)
    refine ⟨p, ?_⟩
    rw [hp]
    convert h1 using 1
    field_simp
  · -- the glide at `C`
    obtain ⟨p, hp⟩ := glide_packing (V := C) (P := A) (Q := B) (r := b / a)
      ((one_le_div ha0).mpr hab) (hT.trans ((wedge_cycle A B C).trans (wedge_cycle B C A)))
      (by
        rw [hBC, hAC, hgB', hgA']
        field_simp)
    refine ⟨p, ?_⟩
    rw [hp]
    convert h1 using 1
    field_simp
  · -- the rotation at `B`
    obtain ⟨W, hW⟩ : ∃ W : Plane, W = b⁻¹ • (C - B) := ⟨_, rfl⟩
    have hbW : b • W = C - B := by
      rw [hW, smul_inv_smul₀ hb0.ne']
    have hWW : gram W W = gram (A - B) (A - B) := by
      rw [hW, gram_smul_left, gram_smul_right, hGG, hgB, hgB']
      field_simp
    have key : (1 + b) ^ 2 * G - a ^ 2 * G = 2 * b * G + 2 * (G - pr) := by
      linear_combination hBA - hgB' + hgA'
    have hDX : D ^ 2 * gram (A - B) (A - B) = gram ((A - B) + W) ((A - B) + W) := by
      rw [gram_add_left, gram_add_right, gram_add_right, gram_comm W (A - B), hWW, hGG, hW,
        gram_smul_right, hAB, hD2]
      field_simp
      linear_combination key
    have ha4 : D ^ 2 * b < (1 + b) ^ 2 := by
      rw [hD2, div_mul_cancel₀ _ hb0.ne']
      have := pow_pos ha0 2
      linarith
    obtain ⟨p, hp⟩ := rotation_packing (V := B) (X := A - B) (W := W) hb0 hb1 hD0 ha4
      (by rw [hbW]; exact hT.trans ((wedge_cycle A B C).trans (wedge_swap B C A))) hWW hDX
    refine ⟨p, ?_⟩
    rw [hp]
    convert h1 using 1
    rw [hz]
    field_simp

/-- There is no worst triangle. -/
theorem disproof : ¬ ∃ (best : (T : Triangle) → Packing T) (worst : Triangle),
    (∀ (T : Triangle) (p : Packing T), coverage p ≤ coverage (best T)) ∧
    (∀ T : Triangle, coverage (best worst) ≤ coverage (best T)) :=
  no_worst_of_bounds (fun p ↦ coverage p) strict thin

end
end VibeMath
