module

public import VibeMath.Tent

/-!
Euclidean frames and the change of variables from product coordinates.
-/

@[expose] public section

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

def vec (x y : ℝ) : Plane := !₂[x, y]

lemma vec_ext {v w : Plane} (hx : v 0 = w 0) (hy : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

lemma vec_eta (v : Plane) : vec (v 0) (v 1) = v := vec_ext rfl rfl

lemma plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

def frame (o X Y : Plane) (z : XY) := z.1 • X + z.2 • Y + o

lemma frame_continuous (o X Y : Plane) : Continuous (frame o X Y) := by
  unfold frame
  fun_prop

lemma frame_combo (o X Y : Plane) (z w : XY) (a b : ℝ) (h : a + b = 1) :
    frame o X Y (a • z + b • w) = a • frame o X Y z + b • frame o X Y w := by
  ext i
  simp [frame]
  linear_combination -(o i) * h

lemma frame_convex (o X Y : Plane) {s : Set XY} (hs : Convex ℝ s) :
    Convex ℝ (frame o X Y '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨_, hs hx hy ha hb hab, frame_combo _ _ _ _ _ _ _ hab⟩

lemma frame_preimage_convex (o X Y : Plane) {s : Set Plane} (hs : Convex ℝ s) :
    Convex ℝ (frame o X Y ⁻¹' s) := by
  intro x hx y hy a b ha hb hab
  rw [mem_preimage, frame_combo _ _ _ _ _ _ _ hab]
  exact hs hx hy ha hb hab

def axes (X Y : Plane) : Plane →ₗ[ℝ] Plane where
  toFun z := z 0 • X + z 1 • Y
  map_add' x y := by simp [add_smul]; abel
  map_smul' a x := by simp [smul_add, mul_smul]

def jac (X Y : Plane) := |LinearMap.det (axes X Y)|

/-- The determinant of the coordinate vectors, so `jac X Y = |cross X Y|`. -/
def cross (X Y : Plane) : ℝ := X 0 * Y 1 - X 1 * Y 0

lemma det_axes (X Y : Plane) : LinearMap.det (axes X Y) = cross X Y := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, axes, cross]
  ring

lemma jac_eq (X Y : Plane) : jac X Y = |cross X Y| := by rw [jac, det_axes]

lemma coordinate_area (s : Set XY) :
    volume ((fun z : XY ↦ vec z.1 z.2) '' s) = volume s := by
  have he : (fun z : XY ↦ vec z.1 z.2) '' s = (fun v : Plane ↦ (v 0, v 1)) ⁻¹' s := by
    ext v
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact h
    · exact fun hv ↦ ⟨(v 0, v 1), hv, vec_eta v⟩
  rw [he]
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  exact hp.measure_preimage_emb e.measurableEmbedding s

/-- The same determinant occurs in the numerator and denominator of coverage. -/
theorem frame_area (o X Y : Plane) (s : Set XY) :
    volume.real (frame o X Y '' s) = jac X Y * volume.real s := by
  have he : frame o X Y '' s =
      (fun v ↦ v + o) '' (axes X Y '' ((fun z : XY ↦ vec z.1 z.2) '' s)) := by
    rw [image_image, image_image]
    rfl
  rw [he]
  have htrans (u : Set Plane) : volume.real ((fun v ↦ v + o) '' u) = volume.real u :=
    motion_area (IsometryEquiv.addRight o) u
  rw [htrans]
  unfold Measure.real jac
  rw [Measure.addHaar_image_linearMap, coordinate_area, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

lemma frame_bijective {X Y : Plane} (o : Plane) (h : 0 < jac X Y) :
    Function.Bijective (frame o X Y) := by
  have hd := abs_pos.mp h
  let e := (axes X Y).equivOfDetNeZero hd
  constructor
  · intro x y he
    have hh : e (vec x.1 x.2) = e (vec y.1 y.2) := by
      apply add_right_cancel (b := o)
      exact he
    have hv := e.injective hh
    exact Prod.ext (congrArg (fun v : Plane ↦ v 0) hv) (congrArg (fun v : Plane ↦ v 1) hv)
  · intro v
    obtain ⟨w, hw⟩ := e.surjective (v - o)
    refine ⟨(w 0, w 1), ?_⟩
    change e w + o = v
    rw [hw, sub_add_cancel]

def wedge := {z : XY | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

/-- Barycentric coordinates of a point of the closed affine simplex. -/
theorem triangle_image (T : Triangle) :
    T.closedInterior =
      frame (T.points 0) (T.points 1 - T.points 0) (T.points 2 - T.points 0) '' wedge := by
  ext v
  constructor
  · rintro ⟨w, hw, hb, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    rw [Fin.sum_univ_three] at hw ⊢
    refine ⟨(w 1, w 2), ⟨(hb 1).1, (hb 2).1, ?_⟩, ?_⟩
    · dsimp
      linarith [(hb 0).1]
    · ext i
      simp [frame]
      linear_combination -(T.points 0 i) * hw
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    let w : Fin 3 → ℝ := ![1 - x - y, x, y]
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    refine ⟨w, hw, ?_, ?_⟩
    · change 0 ≤ x at hx
      change 0 ≤ y at hy
      change x + y ≤ 1 at hxy
      intro i
      fin_cases i <;> simp [w] <;> constructor <;> linarith
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
      ext i
      simp [frame, w]
      ring

lemma wedge_eq_tent : wedge = tent 0 := by
  ext ⟨x, y⟩
  simp only [wedge, tent, mem_setOf_eq, mem_Icc, zero_mul, sub_zero, one_mul]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨⟨hy, by linarith⟩, hx, by linarith⟩
  · rintro ⟨⟨hy, -⟩, hx, hxy⟩
    exact ⟨hx, hy, by linarith⟩

lemma wedge_area : volume.real wedge = 1 / 2 := by
  rw [wedge_eq_tent]
  exact area_tent ⟨le_rfl, zero_le_one⟩

/-- Affine independence of the vertices: the two edge vectors at the first vertex
are linearly independent. -/
lemma triangle_cross_ne (T : Triangle) :
    cross (T.points 1 - T.points 0) (T.points 2 - T.points 0) ≠ 0 := by
  have hind := T.independent
  rw [affineIndependent_iff_of_fintype] at hind
  set X := T.points 1 - T.points 0 with hX
  set Y := T.points 2 - T.points 0 with hY
  have key : ∀ a b : ℝ, a • X + b • Y = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hw : ∑ i, (![-(a + b), a, b] : Fin 3 → ℝ) i = 0 := by
      simp [Fin.sum_univ_three]
    have h := hind ![-(a + b), a, b] hw (by
      rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three]
      rw [← hab, hX, hY]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, smul_sub]
      module)
    exact ⟨by simpa using h 1, by simpa using h 2⟩
  intro hdet
  unfold cross at hdet
  have h1 := key (Y 1) (-(X 1)) (by
    ext i
    fin_cases i <;> simp <;> linarith)
  have h2 := key (Y 0) (-(X 0)) (by
    ext i
    fin_cases i <;> simp <;> linarith)
  have h3 := key 1 0 (by
    ext i
    fin_cases i <;> simp <;> linarith [neg_eq_zero.mp h1.2, neg_eq_zero.mp h2.2])
  exact one_ne_zero h3.1

lemma triangle_area_pos (T : Triangle) : 0 < volume.real T.closedInterior := by
  rw [triangle_image, frame_area, wedge_area, jac_eq]
  exact mul_pos (abs_pos.mpr (triangle_cross_ne T)) (by norm_num)

lemma jac_pos_of_image {T : Triangle} {o X Y : Plane} {s : Set XY}
    (he : T.closedInterior = frame o X Y '' s) : 0 < jac X Y := by
  have hp := triangle_area_pos T
  rw [he, frame_area] at hp
  exact pos_of_mul_pos_left hp measureReal_nonneg

/-- Frame changes cancel in all ratios once the triangle has positive area. -/
theorem coverage_frame {T : Triangle} (p : Packing T) {o X Y : Plane} {s q : Set XY}
    (he : T.closedInterior = frame o X Y '' s) (hq : p.piece = frame o X Y '' q) :
    coverage p = 2 * volume.real q / volume.real s := by
  have hj := jac_pos_of_image he
  rw [coverage_eq, hq, he, frame_area, frame_area, mul_left_comm 2, mul_div_mul_left _ _ hj.ne']

end
end VibeMath
