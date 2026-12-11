module

public import VibeMath.Shrink

/-!
Uniform approximation of a rescaled Euclidean motion on the unit square.
-/

@[expose] public section

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {a b c e h t u v : ℝ} {s : Set XY}

lemma tent_unit (ht : t ∈ Icc (0 : ℝ) 1) {x y : ℝ} (hp : (x, y) ∈ tent t) :
    x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hy, hl, hr⟩ := hp
  exact ⟨⟨(mul_nonneg ht.1 hy.1).trans hl,
    hr.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ht.2) hy.1))⟩, hy⟩

lemma span_controls_shear (hs : IsCompact s) (hc : Convex ℝ s) (hn : s.Nonempty)
    (hbig : 1 / 8 < volume.real s) (he : |e| ≤ 1)
    (hy : ∀ x y, (x, y) ∈ s → y ∈ Icc (0 : ℝ) 1 ∧ c * x + e * y + v ∈ Icc (0 : ℝ) 1) :
    |c| ≤ 16 := by
  obtain ⟨l, r, hlr, hpi⟩ := section_projection hs hc hn
  have hw : 1 / 8 < r - l := by
    have sub : s ⊆ Icc l r ×ˢ Icc (0 : ℝ) 1 := fun ⟨x, y⟩ hz ↦
      ⟨hpi ▸ mem_image_of_mem Prod.fst hz, (hy x y hz).1⟩
    have h := measureReal_mono (μ := volume.prod volume) sub
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    rw [measureReal_prod_prod, Real.volume_real_Icc_of_le hlr,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, mul_one] at h
    exact hbig.trans_le h
  obtain ⟨⟨l, y⟩, hyl, rfl⟩ := (show l ∈ Prod.fst '' s by rw [hpi]; exact left_mem_Icc.mpr hlr)
  obtain ⟨⟨r, z⟩, hzr, rfl⟩ := (show r ∈ Prod.fst '' s by rw [hpi]; exact right_mem_Icc.mpr hlr)
  obtain ⟨⟨hy₁, hy₂⟩, hy₃, hy₄⟩ := hy l y hyl
  obtain ⟨⟨hz₁, hz₂⟩, hz₃, hz₄⟩ := hy r z hzr
  have hdy : |z - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : |e * (z - y)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ he (abs_nonneg _) hdy
  have hh : |c| * (r - l) ≤ 2 := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (show l ≤ r from hlr)), ← abs_mul]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change 1 / 8 < r - l at hw
  nlinarith [abs_nonneg c]

lemma sign_approx {x y : ℝ} (hu : x ^ 2 + y ^ 2 = 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |σ-x| ≤ |y| := by
  have h : |x| + |y| ≥ 1 := by
    nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y),
      abs_nonneg x, abs_nonneg y]
  have hx : |x| ≤ 1 := by nlinarith [sq_abs x, sq_nonneg y]
  rcases le_total 0 x with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h hx
    exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg (by linarith : 0 ≤ 1 - x)]; linarith⟩
  · rw [abs_of_nonpos h₀] at h hx
    exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos (by linarith : -1 - x ≤ 0)]; linarith⟩

/-- Orthogonality in the metric dx² + h² dy². -/
structure FlatOrthogonal (h a b c e : ℝ) : Prop where
  col₁ : a ^ 2 + h ^ 2 * c ^ 2 = 1
  col₂ : b ^ 2 + h ^ 2 * e ^ 2 = h ^ 2
  cross : a * b + h ^ 2 * c * e = 0

lemma FlatOrthogonal.diag (ho : FlatOrthogonal h a b c e) (hh : 0 < h) : e ^ 2 = a ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
  linear_combination a ^ 2 * ho.col₂ - h ^ 2 * e ^ 2 * ho.col₁ - (a * b - h ^ 2 * c * e) * ho.cross

lemma FlatOrthogonal.approx (ho : FlatOrthogonal h a b c e) (hh : 0 < h) (hC : |c| ≤ 16) :
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      |σ-a| ≤ 16 * h ∧ |τ-e| ≤ 16 * h ∧ |b| ≤ h := by
  have hbound : |h * c| ≤ 16 * h := by rw [abs_mul, abs_of_pos hh]; nlinarith
  obtain ⟨σ, hσ, ha⟩ := sign_approx (x := a) (y := h * c) (by rw [mul_pow]; exact ho.col₁)
  obtain ⟨τ, hτ, he⟩ := sign_approx (x := e) (y := h * c)
    (by rw [ho.diag hh, mul_pow]; exact ho.col₁)
  exact ⟨σ, τ, hσ, hτ, ha.trans hbound, he.trans hbound, by nlinarith [ho.col₂, sq_abs b, sq_nonneg (h * e)]⟩

lemma rounded_coordinate {σ x y r : ℝ} (hh : 0 < h) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (ha : |σ-a| ≤ 16 * h) (hb : |b| ≤ h) :
    |(σ*x + (r - 20 * h)) - (a * x + b * y + r)| ≤ 40 * h ∧
    (σ*x + (r - 20 * h)) ≤ a * x + b * y + r - 2 * h := by
  have h₁ : |(σ-a) * x| ≤ 16 * h := by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_mul_of_nonneg_right ha hx.1).trans (mul_le_of_le_one_right (by positivity) hx.2)
  have h₂ : |b * y| ≤ h := by
    rw [abs_mul, abs_of_nonneg hy.1]
    exact (mul_le_mul_of_nonneg_right hb hy.1).trans (mul_le_of_le_one_right hh.le hy.2)
  obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅, h₆⟩ := abs_le.mp h₂
  rw [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma strict_shift {α β k x y X Y X' Y' : ℝ}
    (hh : 0 < h) (ha : 0 ≤ α) (hb : 0 ≤ β) (hn : 0 < α+β)
    (hy : 0 ≤ y) (hY : Y ≤ 1)
    (h1 : k ≤ α*x+β*y) (h2 : α*X+β*Y ≤ k)
    (hdx : X' ≤ X - 2 * h) (hdy : Y' ≤ Y - 2 * h) :
    k ≤ α*x + (β+h * (α+β)) * y ∧ α*X'+(β+h * (α+β)) * Y' < k := by
  have hp := mul_pos hh hn
  constructor
  · linarith [mul_nonneg hp.le hy]
  · have hu : Y' ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_left hdx ha, mul_le_mul_of_nonneg_left hdy hb,
      mul_le_of_le_one_right hp.le hu]

theorem flat_bound {α β k : ℝ} (ht : t = 1 - d ∨ t = d) (hh : 0 < h)
    (hs : IsCompact s) (hc : Convex ℝ s) (hn : s.Nonempty)
    (ho : FlatOrthogonal h a b c e)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hnorm : 0 < α+β)
    (fit : ∀ x y, (x, y) ∈ s → (x, y) ∈ tent t ∧
      (a * x + b * y + u, c * x + e * y + v) ∈ tent t ∧
      k ≤ α*x+β*y ∧ α*(a * x + b * y + u)+β*(c * x + e * y + v) ≤ k) :
    4 * volume.real s ≤ cutoff * (1 + 240 * h) ^ 2 := by
  by_cases hbig : 1 / 8 < volume.real s
  case neg =>
    have hk : 1 / 2 ≤ cutoff := by linarith [shallow_bound 0 (by norm_num)]
    have hpos : 0 < cutoff := by linarith
    exact (show 4 * volume.real s ≤ cutoff by linarith).trans
      (le_mul_of_one_le_right hpos.le (by nlinarith))
  obtain ⟨ht₁, ht₂, _⟩ := tent_parameters ht
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht₁.le, ht₂.le⟩
  have he : |e| ≤ 1 := by nlinarith [sq_abs e, ho.diag hh, ho.col₁, sq_nonneg (h * c)]
  have hC := span_controls_shear (v := v) (c := c) hs hc hn hbig he
    (fun x y hz ↦ ⟨(fit x y hz).1.1, (fit x y hz).2.1.1⟩)
  obtain ⟨σ, τ, hσ, hτ, hsa, hte, hb'⟩ := ho.approx hh hC
  let w := fun x y : ℝ ↦ c * x+τ*y + v - 20 * h
  have hw (x y z : ℝ) : |w x y - w x z| = |y - z| := by
    unfold w
    rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul]
    rcases hτ with rfl | rfl <;> simp
  rw [show (240 : ℝ) * h = 6 * (40 * h) by ring]
  apply squeeze_bound (u := u - 20 * h) (b := k) ht (by positivity) hs hc hn hσ w hw
    (by unfold w; fun_prop) ha (show 0 < β+h * (α+β) by positivity)
  intro x y hz
  obtain ⟨h1, h2, h3, h4⟩ := fit x y hz
  obtain ⟨hx, hy⟩ := tent_unit hti h1
  have dx := rounded_coordinate (r := u) hh hx hy hsa hb'
  have dy : |w x y - (c * x + e * y + v)| ≤ 40 * h ∧ w x y ≤ c * x + e * y + v - 2 * h := by
    have aux := rounded_coordinate (r := c * x + v) (b := 0) hh hy hx hte (by simpa using hh.le)
    unfold w
    rw [abs_le] at aux ⊢
    rcases aux with ⟨⟨_, _⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  exact ⟨h1, squeeze_mem hti (by positivity) h2 dx.1 dy.1,
    strict_shift hh ha hb hnorm hy.1 h2.1.2 h3 h4 dx.2 dy.2⟩

end
end VibeMath
