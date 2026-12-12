module

public import VibeMath.MixedArea
public import VibeMath.TriangleGauge

/-!
# Triangle generators and the three support values in an oblique frame
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open Set MeasureTheory OMA.S_mo_352563 TriangleSum
open scoped Pointwise NNReal

abbrev BasisMap := XY ≃L[ℝ] Plane
abbrev Form := Plane →L[ℝ] ℝ

def maximum (f : Form) (P : Body) := sSup (f '' (P : Set Plane))

lemma maximum_spec (f : Form) (P : Body) : IsGreatest (f '' (P : Set Plane)) (maximum f P) := by
  obtain ⟨x, hx⟩ := (P.isCompact.image f.continuous).exists_isGreatest (P.nonempty.image f)
  rwa [maximum, hx.csSup_eq]

lemma le_maximum (f : Form) {P : Body} {x : Plane} (hx : x ∈ P) : f x ≤ maximum f P :=
  (maximum_spec f P).2 (mem_image_of_mem _ hx)

private lemma maximum_eq (f : Form) (P : Body) {a : ℝ}
    (bound : ∀ x ∈ P, f x ≤ a) (hit : ∃ x ∈ P, f x = a) : maximum f P = a :=
  (maximum_spec f P).unique ⟨hit, by rintro _ ⟨x, hx, rfl⟩; exact bound x hx⟩

/-- Support functions are additive on Minkowski sums and homogeneous for nonnegative scales. -/
def support (f : Form) : Body →ₗ[ℝ≥0] ℝ where
  toFun := maximum f
  map_add' P Q := by
    apply maximum_eq
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [map_add]
      exact add_le_add (le_maximum f hx) (le_maximum f hy)
    · obtain ⟨x, hx, ex⟩ := (maximum_spec f P).1
      obtain ⟨y, hy, ey⟩ := (maximum_spec f Q).1
      exact ⟨x + y, add_mem_add hx hy, by rw [map_add, ex, ey]⟩
  map_smul' r P := by
    change maximum f (r • P) = (r : ℝ) * maximum f P
    apply maximum_eq
    · rintro _ ⟨x, hx, rfl⟩
      change f ((r : ℝ) • x) ≤ _
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_maximum f hx) r.property
    · obtain ⟨x, hx, e⟩ := (maximum_spec f P).1
      exact ⟨(r : ℝ) • x, ⟨x, hx, rfl⟩, by rw [map_smul, smul_eq_mul, e]⟩

def xf (B : BasisMap) : Form := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp B.symm.toContinuousLinearMap
def yf (B : BasisMap) : Form := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp B.symm.toContinuousLinearMap
def roof (B : BasisMap) (s : ℝ) : Form := xf B + s • yf B

def xmin (B : BasisMap) (P : Body) := -maximum (-xf B) P
def ymin (B : BasisMap) (P : Body) := -maximum (-yf B) P

def cost (B : BasisMap) (s : ℝ) : Body →ₗ[ℝ≥0] ℝ :=
  support (roof B s) + support (-xf B) + s • support (-yf B)

theorem cost_value (B : BasisMap) (s : ℝ) (P : Body) :
    cost B s P = maximum (roof B s) P - xmin B P - s * ymin B P := by
  change maximum (roof B s) P + maximum (-xf B) P + s * maximum (-yf B) P = _
  unfold xmin ymin
  ring

theorem frame_supports (B : BasisMap) (s : ℝ) (P : Body) :
    Supports (B.symm '' (P : Set Plane)) s (xmin B P) (ymin B P) (maximum (roof B s) P) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, ?_, le_maximum (roof B s) hp⟩
    · exact neg_le.mp (le_maximum (-xf B) hp)
    · exact neg_le.mp (le_maximum (-yf B) hp)
  · obtain ⟨p, hp, he⟩ := (maximum_spec (-xf B) P).1
    exact ⟨_, mem_image_of_mem B.symm hp, by change xf B p = -_; change -xf B p = _ at he; linarith⟩
  · obtain ⟨p, hp, he⟩ := (maximum_spec (-yf B) P).1
    exact ⟨_, mem_image_of_mem B.symm hp, by change yf B p = -_; change -yf B p = _ at he; linarith⟩
  · obtain ⟨p, hp, he⟩ := (maximum_spec (roof B s) P).1
    exact ⟨_, mem_image_of_mem B.symm hp, he⟩

def factor (B : BasisMap) := jac (B (1, 0)) (B (0, 1))

theorem basis_frame (B : BasisMap) (o : Plane) (z : XY) :
    B z + o = frame o (B (1, 0)) (B (0, 1)) z := by
  have he : z = z.1 • ((1, 0) : XY) + z.2 • ((0, 1) : XY) := by ext <;> simp
  calc
    B z + o = B (z.1 • ((1, 0) : XY) + z.2 • ((0, 1) : XY)) + o :=
      congrArg (fun w ↦ B w + o) he
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

theorem basis_area (B : BasisMap) (o : Plane) (C : Set XY) :
    volume.real ((fun z ↦ B z + o) '' C) = factor B * volume.real C := by
  simp_rw [basis_frame]
  exact frame_area _ _ _ _

theorem area_right (s : ℝ) (hs : 0 ≤ s) : volume.real (rightTri s 1) = s / 2 := by
  have H : Supports ({0}:Set XY) s 0 0 0 := by
    constructor <;> simp
  have h := area_add_right H (convex_singleton (0 : XY)) isCompact_singleton hs zero_le_one
  have he : ({0}:Set XY) + rightTri s 1 = rightTri s 1 := by simp
  simpa [he, Measure.real] using h

theorem right_scale (s : ℝ) (hs : 0 ≤ s) (t : ℝ≥0) :
    (t : ℝ) • rightTri s 1 = rightTri s t := by
  obtain ⟨t, ht0⟩ := t
  change t • rightTri s 1 = rightTri s t
  ext z
  constructor
  · rintro ⟨z, ⟨hx, hy, hy', hm⟩, rfl⟩
    change 0 ≤ (t : ℝ) * z.1 ∧ 0 ≤ (t : ℝ) * z.2 ∧ _ ∧ _
    refine ⟨mul_nonneg ht0 hx, mul_nonneg ht0 hy, ?_, ?_⟩
    · simpa using mul_le_mul_of_nonneg_left hy' ht0
    · change (t : ℝ) * z.1 + s * ((t : ℝ) * z.2) ≤ _
      calc
        _ = (t : ℝ) * (z.1 + s * z.2) := by ring
        _ ≤ (t : ℝ) * (s * 1) := mul_le_mul_of_nonneg_left hm ht0
        _ = _ := by ring
  · rintro ⟨hx, hy, hy', hm⟩
    rcases ht0.eq_or_lt with ht | ht
    · have hy0 : z.2 = 0 := le_antisymm (hy'.trans_eq ht.symm) hy
      have hx0 : z.1 = 0 := le_antisymm (by simpa [hy0, ← ht] using hm) hx
      have hz : z = 0 := Prod.ext hx0 hy0
      refine ⟨0, ⟨by simp, by simp, by simp, by simpa using hs⟩, ?_⟩
      simp [hz]
    · refine ⟨(z.1 / (t : ℝ), z.2 / (t : ℝ)), ⟨div_nonneg hx ht.le, div_nonneg hy ht.le,
        (div_le_one ht).2 hy', ?_⟩, ?_⟩
      · change z.1 / (t : ℝ) + s * (z.2 / (t : ℝ)) ≤ s * 1
        rw [← mul_div_assoc, ← add_div, mul_one]
        exact (div_le_iff₀ ht).2 hm
      · ext <;> simp [smul_eq_mul] <;> field_simp [ht.ne']

def triangleBody (B : BasisMap) (o : Plane) (s : ℝ≥0) : Body where
  carrier := (fun z ↦ B z + o) '' rightTri s 1
  convex' := by
    simp_rw [basis_frame]
    exact frame_convex _ _ _ (rightTri_convex _ _)
  isCompact' := (rightTri_compact s.property _).image (B.continuous.add continuous_const)
  nonempty' := ⟨B 0 + o, 0, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩

theorem triangle_area (B : BasisMap) (o : Plane) (s : ℝ≥0) :
    area (triangleBody B o s) = factor B * ((s : ℝ) / 2) := by
  change volume.real ((fun z ↦ B z + o) '' rightTri s 1) = _
  exact (basis_area _ _ _).trans (congrArg (factor B * ·) (area_right (s : ℝ) s.property))

def triangleGenerator (B : BasisMap) (o : Plane) (s : ℝ≥0) : Generator where
  shape := triangleBody B o s
  coeff := factor B • cost B s
  expand P t := by
    let C := B.symm '' (P : Set Plane)
    have he : (↑(P + t • triangleBody B o s) : Set Plane) =
        (fun z ↦ B z + (t : ℝ) • o) '' (C + rightTri s t) := by
      change (P : Set Plane) + (t : ℝ) • ((fun z ↦ B z + o) '' rightTri s 1) = _
      erw [← right_scale (s : ℝ) s.property t]
      ext z
      constructor
      · rintro ⟨p, hp, _, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
        exact ⟨B.symm p + (t : ℝ) • q, add_mem_add (mem_image_of_mem _ hp) ⟨q, hq, rfl⟩,
          by simp [map_smul, smul_add, add_assoc]⟩
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
        refine ⟨p, hp, (t : ℝ) • (B q + o), ⟨_, ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
        simp [map_smul, smul_add, add_assoc]
    have hC : volume.real (P : Set Plane) = factor B * volume.real C := by
      have hh := basis_area B 0 C
      simpa [C, image_image] using hh
    have h := area_add_right (frame_supports B s P)
      (P.convex.linear_image B.symm.toLinearEquiv.toLinearMap)
      (P.isCompact.image B.symm.continuous) s.property t.property
    change volume.real (C + rightTri (s : ℝ) (t : ℝ)) = volume.real C + _ + _ at h
    erw [area, he, basis_area, h, triangle_area, LinearMap.smul_apply, smul_eq_mul,
      cost_value, area, hC]
    ring_nf
    rfl

end
end VibeMath.MixedArea
