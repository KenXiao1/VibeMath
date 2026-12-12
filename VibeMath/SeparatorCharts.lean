module

public import VibeMath.Anchoring

/-!
# Every packing occurs in one of the three edge charts

Choose the low and high vertices of a separating functional. Swapping the
copies and reversing the functional if necessary lets us take a cyclically
ordered edge. The third vertex fixes a parameter in the entire closed interval
from zero to one.
-/

@[expose] public section
namespace VibeMath.MixedArea
noncomputable section
open MeasureTheory Set OMA.S_mo_352563 TriangleSum
open scoped NNReal

/-- A labeling of the vertices in which `i` and `j` will be the low and high vertices. -/
structure Edge (T : Triangle) where
  i : Plane
  j : Plane
  k : Plane
  image : T.closedInterior = frame i (j - i) (k - i) '' wedge

def cyclic (T : Triangle) : Fin 3 → Edge T :=
  let a := T.points 0
  let b := T.points 1
  let c := T.points 2
  let hab := triangle_image T
  let hbc := hab.trans (wedge_cycle a b c)
  ![⟨a, b, c, hab⟩, ⟨b, c, a, hbc⟩, ⟨c, a, b, hbc.trans (wedge_cycle b c a)⟩]

namespace Edge
variable {T : Triangle} (e : Edge T)

def axesMap : XY →ₗ[ℝ] Plane where
  toFun z := z.1 • (e.j - e.i) + z.2 • (e.k - e.i)
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' a z := by simp [smul_add, smul_smul]

lemma bijective : Function.Bijective e.axesMap := by
  have he : frame 0 (e.j - e.i) (e.k - e.i) = e.axesMap := by
    funext z
    rw [frame, add_zero]
    rfl
  rw [← he]
  exact frame_bijective 0 (jac_pos_of_image e.image)

def basis : BasisMap := (LinearEquiv.ofBijective e.axesMap e.bijective).toContinuousLinearEquiv

theorem basis_apply (z : XY) : e.basis z = z.1 • (e.j - e.i) + z.2 • (e.k - e.i) := rfl

lemma image_basis : T.closedInterior = (triangleBody e.basis e.i 1 : Set Plane) := by
  have eq : rightTri 1 1 = wedge := by
    ext z
    simp [wedge, rightTri]
    grind
  change T.closedInterior = (fun z ↦ e.basis z + e.i) '' rightTri 1 1
  rw [eq]
  exact e.image

def directions (Q : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ≥0) (hs : s ≤ 1) : Directions T :=
  ⟨e.i, e.basis, Q, s, hs, e.image_basis⟩

def Ordered (f : Form) : Prop := f e.i ≤ f e.k ∧ f e.k ≤ f e.j

theorem width_pos (f : Form) (hf : f ≠ 0) (h : e.Ordered f) : 0 < f e.j - f e.i := by
  have hle := h.1.trans h.2
  refine sub_pos.mpr (lt_of_le_of_ne hle fun he ↦ hf ?_)
  have hj : f (e.j - e.i) = 0 := by rw [map_sub, he, sub_self]
  have hk : f (e.k - e.i) = 0 := by rw [map_sub]; linarith [h.1, h.2]
  ext x
  obtain ⟨z, rfl⟩ := e.basis.surjective x
  simp [basis_apply, map_add, map_smul, hj, hk]

theorem normalized (f : Form) (hf : f ≠ 0) (h : e.Ordered f)
    (Q : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ (s : ℝ≥0) (hs : s ≤ 1), ∀ p : Plane,
      (e.directions Q s hs).level p = (f p - f e.i) / (f e.j - f e.i) := by
  have hw := e.width_pos f hf h
  let s : ℝ≥0 := ⟨(f e.k - f e.i) / (f e.j - f e.i), div_nonneg (sub_nonneg.mpr h.1) hw.le⟩
  have hs : s ≤ 1 := by
    change (f e.k - f e.i) / (f e.j - f e.i) ≤ 1
    exact (div_le_one hw).2 (sub_le_sub h.2 le_rfl)
  refine ⟨s, hs, fun p ↦ ?_⟩
  let D := e.directions Q s hs
  obtain ⟨z, hz⟩ := e.basis.surjective (p - e.i)
  have hp : D.basis z + D.origin = p := by change e.basis z + e.i = p; rw [hz, sub_add_cancel]
  rw [← hp, D.first_level]
  change z.1 + ((f e.k - f e.i) / (f e.j - f e.i)) * z.2 =
    (f (e.basis z + e.i) - f e.i) / (f e.j - f e.i)
  rw [basis_apply, map_add, map_add, map_smul, map_smul, map_sub, map_sub]
  simp only [smul_eq_mul]
  field_simp
  ring

end Edge

variable {T : Triangle}

theorem choose_edge (T : Triangle) (f : Form) :
    ∃ n, (cyclic T n).Ordered f ∨ (cyclic T n).Ordered (-f) := by
  let a := T.points 0
  let b := T.points 1
  let c := T.points 2
  have h₀ : (cyclic T 0).Ordered f ∨ (cyclic T 0).Ordered (-f) ↔
      (f a ≤ f c ∧ f c ≤ f b) ∨ (-f a ≤ -f c ∧ -f c ≤ -f b) := Iff.rfl
  have h₁ : (cyclic T 1).Ordered f ∨ (cyclic T 1).Ordered (-f) ↔
      (f b ≤ f a ∧ f a ≤ f c) ∨ (-f b ≤ -f a ∧ -f a ≤ -f c) := Iff.rfl
  have h₂ : (cyclic T 2).Ordered f ∨ (cyclic T 2).Ordered (-f) ↔
      (f c ≤ f b ∧ f b ≤ f a) ∨ (-f c ≤ -f b ∧ -f b ≤ -f a) := Iff.rfl
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  erw [h₀, h₁, h₂]
  grind

def reverse (p : Packing T) : Packing T where
  piece := p.motion '' p.piece
  motion := p.motion.symm
  compact_piece := p.compact_piece.image p.motion.continuous
  convex_piece := mate_convex p
  hasInterior := mate_interior p
  first_inside := p.second_inside
  second_inside := by simpa [image_image] using p.first_inside
  separate := by simpa [image_image] using p.separate.symm

theorem coverage_reverse (p : Packing T) : coverage (reverse p) = coverage p := by
  rw [coverage_eq, coverage_eq]
  change 2 * volume.real (p.motion '' p.piece) / _ = _
  rw [motion_area]

def ofPacking (p : Packing T) : Body :=
  ⟨p.piece, p.convex_piece, p.compact_piece, p.hasInterior.mono interior_subset⟩

theorem ofPacking_area (p : Packing T) :
    2 * area (ofPacking p) / volume.real T.closedInterior = coverage p := (coverage_eq p).symm

namespace Directions

/-- A packing with the specified orthogonal part and separator direction.
The translation and the position of the separating line remain free. -/
def Prescribed (D : Directions T) (p : Packing T) : Prop :=
  (∀ x y, D.orthogonalPart (x - y) = p.motion x - p.motion y) ∧
    ∃ k, ∀ x ∈ p.piece, D.level x ≤ k ∧ k ≤ D.level (p.motion x)

variable (D : Directions T)

theorem fits_of_prescribed (p : Packing T) (hp : D.Prescribed p) : D.Fits (ofPacking p) := by
  obtain ⟨hQ, k, hk⟩ := hp
  let u := D.basis.symm (-D.origin)
  let v := D.secondBasis.symm (D.orthogonalPart.symm (p.motion 0) - D.secondOrigin)
  have hu (x : Plane) : D.basis (D.basis.symm x + u) + D.origin = x := by simp [u]
  have hv (x : Plane) :
      D.orthogonalPart (D.secondBasis (D.secondBasis.symm x + v) + D.secondOrigin) =
      p.motion x := by
    have hlin := hQ x 0
    rw [sub_zero] at hlin
    simp only [v, map_add, ContinuousLinearEquiv.apply_symm_apply, add_assoc, sub_add_cancel,
      LinearIsometryEquiv.apply_symm_apply, hlin]
  refine ⟨u, v, k, ?_, ?_⟩
  · intro x hx
    constructor
    · apply (D.first_inside _).1
      rw [hu]
      exact p.first_inside hx
    · rw [← D.first_level, hu]
      exact (hk x hx).1
  · intro x hx
    constructor
    · apply (D.second_inside _).1
      rw [hv]
      exact p.second_inside (mem_image_of_mem _ hx)
    · have hlow := (hk x hx).2
      rw [← hv x, D.second_level] at hlow
      exact le_sub_comm.mp hlow

end Directions

/-- For this orientation and normalized separator the given packing meets all three constraints. -/
theorem capture (p : Packing T) (e : Edge T) (f : Form) (b : ℝ)
    (hf : f ≠ 0) (ho : e.Ordered f)
    (hl : ∀ x ∈ p.piece, f x ≤ b) (hh : ∀ x ∈ p.piece, b ≤ f (p.motion x)) :
    ∃ (Q : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ≥0) (hs : s ≤ 1),
      (e.directions Q s hs).Fits (ofPacking p) := by
  let Q := p.motion.toRealAffineIsometryEquiv.linearIsometryEquiv
  obtain ⟨s, hs, hlevel⟩ := e.normalized f hf ho Q
  let D := e.directions Q s hs
  have hw := e.width_pos f hf ho
  refine ⟨Q, s, hs, D.fits_of_prescribed p ⟨?_, (b - f e.i) / (f e.j - f e.i), ?_⟩⟩
  · intro x y
    exact p.motion.toRealAffineIsometryEquiv.map_vsub x y
  · intro x hx
    rw [hlevel, hlevel]
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub (hl x hx) le_rfl) hw.le,
      div_le_div_of_nonneg_right (sub_le_sub (hh x hx) le_rfl) hw.le⟩

/-- Reversing the ordered pair allows the same three cyclic edges for every triangle. -/
theorem all_packings (p : Packing T) :
    ∃ (n : Fin 3) (Q : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ≥0) (hs : s ≤ 1) (P : Body),
      ((cyclic T n).directions Q s hs).Fits P ∧
      2 * area P / volume.real T.closedInterior = coverage p := by
  obtain ⟨f, b, hf, hlo, hhi⟩ := packing_separator p
  obtain ⟨n, hn | hn⟩ := choose_edge T f
  · obtain ⟨Q, s, hs, h⟩ := capture p (cyclic T n) f b hf hn hlo hhi
    exact ⟨n, Q, s, hs, _, h, ofPacking_area p⟩
  · have hl : ∀ x ∈ (reverse p).piece, (-f) x ≤ -b := by
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (hhi x hx)
    have hh : ∀ x ∈ (reverse p).piece, -b ≤ (-f) ((reverse p).motion x) := by
      rintro _ ⟨x, hx, rfl⟩
      change -b ≤ -f (p.motion.symm (p.motion x))
      rw [p.motion.symm_apply_apply]
      exact neg_le_neg (hlo x hx)
    obtain ⟨Q, s, hs, h⟩ := capture (reverse p) (cyclic T n) (-f) (-b) (neg_ne_zero.mpr hf) hn hl hh
    exact ⟨n, Q, s, hs, _, h, (ofPacking_area _).trans (coverage_reverse p)⟩

end
end VibeMath.MixedArea
