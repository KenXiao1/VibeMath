module

public import VibeMath.Frame
public import VibeMath.ThinMotion

/-!
A genuine nondegenerate Euclidean triangle and the exact rescaled motion of each packing.
-/

@[expose] public section

namespace VibeMath
noncomputable section
open MeasureTheory Set OMA.S_mo_352563

variable {o X Y : Plane} {h t : ℝ} {T : Triangle}

theorem tent_frame (o X Y : Plane) (t : ℝ) :
    frame o X (t • X + Y) '' wedge = frame o X Y '' tent t := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,⟨h₁,h₂,h₃⟩,rfl⟩
    change 0 ≤ x at h₁
    change 0 ≤ y at h₂
    change x+y ≤ 1 at h₃
    refine ⟨(x+t*y,y), ?_, ?_⟩
    · simp only [tent, mem_setOf_eq, mem_Icc]
      exact ⟨⟨h₂, by linarith⟩, by linarith, by linarith⟩
    · ext i
      simp [frame]
      ring
  · rintro ⟨⟨x,y⟩,⟨⟨hy,_⟩,hl,hr⟩,rfl⟩
    refine ⟨(x-t*y,y), ⟨sub_nonneg.mpr hl, hy, ?_⟩, ?_⟩
    · change x ≤ 1-(1-t)*y at hr
      dsimp
      linarith
    · ext i
      simp [frame]
      ring

def skinny (hh : 0 < h) : Triangle where
  points := ![0, vec 1 0, vec (1-d) h]
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hs
    rw [Finset.weightedVSub_eq_linear_combination _ hw,Fin.sum_univ_three] at hs
    have hx := congrArg (fun z : Plane ↦ z 0) hs
    have hy := congrArg (fun z : Plane ↦ z 1) hs
    simp [vec] at hx hy
    have hz : w 2 = 0 := by simpa [hh.ne'] using hy
    simp [hz] at hx
    rw [Fin.sum_univ_three] at hw
    intro i
    fin_cases i <;> simp <;> linarith

lemma skinny_image (hh : 0 < h) :
    (skinny hh).closedInterior = frame 0 (vec 1 0) (vec 0 h) '' tent (1-d) := by
  rw [triangle_image, ← tent_frame]
  have he : vec (1-d) h = (1-d) • vec 1 0 + vec 0 h := by
    apply vec_ext <;> simp [vec]
  change frame 0 (vec 1 0 - 0) (vec (1-d) h - 0) '' wedge = _
  rw [sub_zero,sub_zero,he]

lemma skinny_image_rev (hh : 0 < h) :
    (skinny hh).closedInterior = frame (vec 1 0) (-(vec 1 0)) (vec 0 h) '' tent d := by
  rw [skinny_image]
  have he (x y : ℝ) :
      frame (vec 1 0) (-(vec 1 0)) (vec 0 h) (1-x,y) =
        frame 0 (vec 1 0) (vec 0 h) (x,y) := by
    ext i
    simp [frame]
    ring
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    refine ⟨(1-x,y),?_,he _ _⟩
    simp only [tent,mem_setOf_eq] at hz ⊢
    exact ⟨hz.1,by linarith [hz.2.2],by linarith [hz.2.1]⟩
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    refine ⟨(1-x,y),?_,by rw [← he, sub_sub_cancel]⟩
    simp only [tent,mem_setOf_eq] at hz ⊢
    exact ⟨hz.1,by linarith [hz.2.2],by linarith [hz.2.1]⟩

lemma frame_motion (o X Y : Plane) (g : Plane ≃ᵢ Plane) (hj : 0 < jac X Y) :
    ∃ a b c e u v : ℝ, ∀ x y : ℝ, g (frame o X Y (x,y)) =
      frame o X Y (a*x+b*y+u,c*x+e*y+v) := by
  have surj := (frame_bijective o hj).2
  obtain ⟨⟨u,v⟩,h₀⟩ := surj (g o)
  obtain ⟨⟨a,c⟩,h₁⟩ := surj (g (X+o))
  obtain ⟨⟨b,e⟩,h₂⟩ := surj (g (Y+o))
  refine ⟨a-u,b-u,c-v,e-v,u,v,fun x y ↦ ?_⟩
  have hg (p : Plane) : g p = g.toRealLinearIsometryEquiv p + g 0 := by simp
  have aff : g (frame o X Y (x,y)) =
      x • (g (X+o) - g o) + y • (g (Y+o) - g o) + g o := by
    rw [hg (frame _ _ _ _), hg (X+o), hg (Y+o), hg o]
    simp only [frame, map_add, map_smul, add_sub_add_right_eq_sub, add_sub_cancel_right]
    abel
  rw [aff,← h₀,← h₁,← h₂]
  ext i
  simp [frame]
  ring

def flatMetric (o X Y : Plane) (h : ℝ) : Prop :=
  ∀ x y z w : ℝ, dist (frame o X Y (x,y)) (frame o X Y (z,w)) ^ 2 =
    (x-z)^2 + h^2*(y-w)^2

lemma flat_motion {a b c e u v : ℝ} (g : Plane ≃ᵢ Plane) (hd : flatMetric o X Y h)
    (hg : ∀ x y, g (frame o X Y (x,y)) = frame o X Y (a*x+b*y+u,c*x+e*y+v)) :
    FlatOrthogonal h a b c e := by
  have q (x y : ℝ) : (a*x+b*y)^2 + h^2*(c*x+e*y)^2 = x^2 + h^2*y^2 := by
    have hq : dist (g (frame o X Y (x,y))) (g (frame o X Y (0,0))) ^ 2 =
        dist (frame o X Y (x,y)) (frame o X Y (0,0)) ^ 2 := by
      rw [g.dist_eq]
    rw [hg,hg,hd,hd] at hq
    simpa using hq
  have h₁ := q 1 0
  have h₂ := q 0 1
  have h₃ := q 1 1
  simp at h₁ h₂ h₃
  exact ⟨h₁,h₂,by linarith⟩

end
end VibeMath
