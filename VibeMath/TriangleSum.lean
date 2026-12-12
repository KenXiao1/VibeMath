module

public import VibeMath.Polygon

/-!
# Area after Minkowski addition of a triangle

Enclose a convex body in the smallest translate of a positive multiple of the
coordinate triangle. It touches all three sides. Adding another coordinate triangle
translates each of the three missing corner regions and preserves their areas.
-/

@[expose] public section
namespace VibeMath.TriangleSum
noncomputable section
open Set MeasureTheory
open scoped Pointwise

/-- Barycentric coordinates with sum `b`, without dividing by `b`. -/
def coord (b : ℝ) (p : XY) : Fin 3 → ℝ := ![b - p.1 - p.2, p.1, p.2]

def tri (b : ℝ) : Set XY := {p | ∀ i, 0 ≤ coord b p i}

def vertex (i : Fin 3) : XY := ![(0, 0), (1, 0), (0, 1)] i

lemma coord_continuous (b : ℝ) (i : Fin 3) : Continuous (fun p ↦ coord b p i) := by
  fin_cases i <;> dsimp [coord] <;> fun_prop

lemma coord_le_convex (b r : ℝ) (i : Fin 3) : Convex ℝ {x : XY | coord b x i ≤ r} := by
  fin_cases i
  · convert hp_convex (-1) (-1) (r - b) using 1
    ext x
    simp [coord, hp]
    grind
  · exact (convex_Iic r).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  · exact (convex_Iic r).linear_preimage (LinearMap.snd ℝ ℝ ℝ)

lemma tri_mem (b : ℝ) (p : XY) : p ∈ tri b ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ b := by
  change (∀ i, 0 ≤ coord b p i) ↔ _
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [coord]; grind

lemma tri_compact (b : ℝ) : IsCompact (tri b) := by
  apply compact_of_box (a := 0) (b := b) (c := 0) (e := b)
  · change IsClosed {p : XY | ∀ i, 0 ≤ coord b p i}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (coord_continuous b i)
  · intro z hz
    have := (tri_mem b z).1 hz
    exact ⟨⟨this.1, by linarith [this.2.1, this.2.2]⟩, ⟨this.2.1, by linarith [this.1, this.2.2]⟩⟩

lemma area_tri {b : ℝ} (hb : 0 ≤ b) : volume.real (tri b) = b^2 / 2 := by
  have ht (z : XY) (hz : z ∈ tri b) : z.2 ∈ Icc 0 b := by
    obtain ⟨h₁, h₂, h₃⟩ := (tri_mem b z).1 hz
    exact ⟨h₂, by linarith⟩
  have hlen (y : ℝ) (hy : y ∈ Icc 0 b) :
      lengthAt (Prod.swap ⁻¹' tri b) y = (-1) * y + b := by
    rw [length_eq (lo := 0) (hi := b - y) (by linarith [hy.2]) (fun x ↦ ?_)]
    · ring
    · rw [tri_mem]
      simp only [hy.1, true_and]
      grind
  rw [area_one (tri_compact b) hb ht hlen]
  ring

private lemma triple {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (b : ℝ) (p : XY) : coord b p i + coord b p j + coord b p k = b := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [coord] <;> ring

private lemma exhaust : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by decide

private lemma third : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide

private lemma four_sets (F : Fin 4 → Set XY) (hc : ∀ i, Convex ℝ (F i))
    (ht : ∀ i, ∃ x, ∀ j, j ≠ i → x ∈ F j) : ∃ x, ∀ i, x ∈ F i := by
  have hd : Module.finrank ℝ XY = 2 := by simp [XY, Module.finrank_prod]
  have h := Convex.helly_theorem (F := F) (s := Finset.univ)
    (by rw [hd]; decide) (fun i _ ↦ hc i) (by
      intro I _ hI
      have hn : ∃ i, i ∉ I := by
        by_contra! hall
        have hu : I = Finset.univ := Finset.eq_univ_of_forall hall
        simp [hu, hd] at hI
      obtain ⟨i, hi⟩ := hn
      obtain ⟨x, hx⟩ := ht i
      exact ⟨x, mem_iInter₂.mpr fun j hj ↦ hx j (fun e ↦ hi (e ▸ hj))⟩)
  simpa using h

/-- At corner `i` the coordinates on the other two facets constrain a point of `C`. -/
def fitsCorner (C : Set XY) (b B : ℝ) (z : XY) (i : Fin 3) : Prop :=
  ∃ p ∈ C, ∀ j, j ≠ i → coord b p j ≤ coord B z j

private theorem add_iff {C : Set XY} (hc : Convex ℝ C) {b t : ℝ} (ht : 0 ≤ t) (z : XY) :
    z ∈ C + tri t ↔ ∀ i, fitsCorner C b (b + t) z i := by
  have dominates (p : XY) : z - p ∈ tri t ↔ ∀ i, coord b p i ≤ coord (b + t) z i := by
    rw [tri_mem]
    simp [Fin.forall_fin_succ, coord]
    grind
  constructor
  · rintro ⟨p, hp, w, hw, rfl⟩ i
    exact ⟨p, hp, fun j _ ↦ (dominates p).mp (by simpa using hw) j⟩
  · intro H
    let F : Fin 4 → Set XY := Fin.cases C (fun j ↦ {p | coord b p j ≤ coord (b + t) z j})
    obtain ⟨p, hp⟩ := four_sets F (Fin.cases hc fun j ↦ coord_le_convex _ _ j) (by
      refine Fin.cases ?_ ?_
      · refine ⟨z, Fin.cases (fun hn ↦ (hn rfl).elim) ?_⟩
        intro j _
        change coord b z j ≤ coord (b + t) z j
        fin_cases j <;> simp [coord]
        linarith
      · intro i
        obtain ⟨q, hq, h⟩ := H i
        exact ⟨q, Fin.cases (fun _ ↦ hq) (fun j hji ↦ h j (fun e ↦ hji (congrArg Fin.succ e)))⟩)
    exact ⟨p, hp 0, z - p, (dominates p).2 (fun i ↦ hp i.succ), by abel_nf⟩

structure Enclosed (C : Set XY) (b : ℝ) : Prop where
  inside : C ⊆ tri b
  touches : ∀ i, ∃ p ∈ C, coord b p i = 0

private lemma missing_pair {C : Set XY} {b B : ℝ} {z : XY} {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h : ¬ fitsCorner C b B z i)
    {p : XY} (hp : p ∈ C) (hj : coord b p j ≤ coord B z j) : coord B z k < coord b p k := by
  by_contra! hk
  apply h
  refine ⟨p, hp, fun l hl ↦ ?_⟩
  rcases exhaust i j k ij ik jk l with e|e|e
  · exact (hl e).elim
  · exact e ▸ hj
  · exact e ▸ hk

private lemma at_level {C : Set XY} {b B : ℝ} {z : XY} {i j k : Fin 3}
    (hc : Convex ℝ C) (H : Enclosed C b) (hz : z ∈ tri B)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h : ¬ fitsCorner C b B z i) :
    ∃ p ∈ C, coord b p j = coord B z j := by
  obtain ⟨a, ha, ea⟩ := H.touches j
  obtain ⟨c, hcx, ec⟩ := H.touches k
  have high := missing_pair ik ij jk.symm h hcx (ec ▸ hz k)
  exact (hc.isPreconnected.image _ (coord_continuous b j).continuousOn).Icc_subset
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hcx) ⟨ea ▸ hz j, high.le⟩

def pocket (C : Set XY) (b B : ℝ) (i : Fin 3) :=
  {z | z ∈ tri B ∧ ¬ fitsCorner C b B z i}

private lemma pockets_disjoint {C : Set XY} {b B : ℝ} (hc : Convex ℝ C) (H : Enclosed C b)
    (hb : b ≤ B) : Pairwise (Function.onFun Disjoint (pocket C b B)) := by
  intro i j ij
  change Disjoint (pocket C b B i) (pocket C b B j)
  rw [disjoint_left]
  intro z hi hj
  obtain ⟨k, ki, kj⟩ := third i j
  obtain ⟨p, hp, e⟩ := at_level hc H hi.1 ki.symm ij kj hi.2
  have h₁ := missing_pair ki.symm ij kj hi.2 hp e.le
  have h₂ := missing_pair kj.symm ij.symm ki hj.2 hp e.le
  linarith [triple ij ki.symm kj.symm b p, triple ij ki.symm kj.symm B z]

private lemma room {C : Set XY} {b B : ℝ} (hc : Convex ℝ C) (H : Enclosed C b)
    {i : Fin 3} {z : XY} (hz : z ∈ pocket C b B i) : B - b ≤ coord B z i := by
  obtain ⟨j, ji, -⟩ := third i i
  obtain ⟨k, ki, kj⟩ := third i j
  obtain ⟨p, hp, e⟩ := at_level hc H hz.1 ji.symm ki.symm kj.symm hz.2
  have h := missing_pair ji.symm ki.symm kj.symm hz.2 hp e.le
  linarith [H.inside hp i, triple ji.symm ki.symm kj.symm b p, triple ji.symm ki.symm kj.symm B z]

private lemma closed_corner {C : Set XY} (hC : IsCompact C) (b B : ℝ) (i : Fin 3) :
    IsClosed {z | fitsCorner C b B z i} := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let relation : Set (XY × C) := {v | ∀ j, j ≠ i → coord b v.2.val j ≤ coord B v.1 j}
  have closed : IsClosed relation := by
    simp only [relation, ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_le
      ((coord_continuous b j).comp (continuous_subtype_val.comp continuous_snd))
      ((coord_continuous B j).comp continuous_fst)
  convert isClosedMap_fst_of_compactSpace relation closed using 1
  ext z
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨(z, ⟨x, hx⟩), h, rfl⟩
  · rintro ⟨⟨_, ⟨x, hx⟩⟩, h, rfl⟩
    exact ⟨x, hx, h⟩

private lemma sum_subset {C : Set XY} {b t : ℝ} (H : Enclosed C b) : C + tri t ⊆ tri (b + t) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have ha := (tri_mem _ _).mp (H.inside hx)
  have hb := (tri_mem _ _).mp hy
  rw [tri_mem]
  simp only [Prod.fst_add, Prod.snd_add]
  grind

private lemma deficit {C : Set XY} {b t : ℝ} (hc : Convex ℝ C) (hC : IsCompact C)
    (H : Enclosed C b) (ht : 0 ≤ t) :
    volume.real (tri (b + t)) - volume.real (C + tri t) =
      ∑ i, volume.real (pocket C b (b + t) i) := by
  have hs := sum_subset (t := t) H
  have hsum := hC.add (tri_compact t)
  have eqn : tri (b + t) \ (C + tri t) = ⋃ i, pocket C b (b + t) i := by
    ext z
    simp only [mem_sdiff, add_iff (b := b) hc ht, mem_iUnion, pocket, mem_ofPred_eq]
    push Not
    tauto
  rw [← measureReal_sdiff hs hsum.measurableSet (tri_compact _).measure_lt_top.ne, eqn]
  refine measureReal_iUnion_fintype (pockets_disjoint hc H (by linarith)) ?_ ?_
  · exact fun i ↦ (tri_compact (b + t)).measurableSet.inter
      (closed_corner hC _ _ i).measurableSet.compl
  · exact fun i ↦ (measure_mono
      (show pocket C b (b + t) i ⊆ tri (b + t) from fun _ hz ↦ hz.1)).trans_lt
      (tri_compact _).measure_lt_top |>.ne

private lemma coord_shift (b t : ℝ) (z : XY) (i j : Fin 3) :
    coord (b + t) (z + t • vertex i) j = coord b z j + (if j = i then t else 0) := by
  fin_cases i <;> fin_cases j <;> simp [coord, vertex] <;> ring

private lemma fits_shift (C : Set XY) (b t : ℝ) (z : XY) (i : Fin 3) :
    fitsCorner C b (b + t) (z + t • vertex i) i ↔ fitsCorner C b b z i := by
  unfold fitsCorner
  simp_rw [coord_shift]
  constructor <;> rintro ⟨p, hp, h⟩ <;> refine ⟨p, hp, fun j hj ↦ ?_⟩ <;> simpa [hj] using h j hj

private lemma pocket_shift {C : Set XY} {b t : ℝ} (hc : Convex ℝ C) (H : Enclosed C b)
    (ht : 0 ≤ t) (i : Fin 3) :
    pocket C b (b + t) i = (fun z ↦ z + t • vertex i) '' pocket C b b i := by
  ext z
  constructor
  · intro hz
    let p := z - t • vertex i
    have eqn : p + t • vertex i = z := sub_add_cancel _ _
    obtain ⟨hz₁, hz₂⟩ := hz
    have hr : t ≤ coord (b + t) z i := by
      simpa using room hc H (show z ∈ pocket C b (b + t) i from ⟨hz₁, hz₂⟩)
    refine ⟨p, ⟨fun j ↦ ?_, ?_⟩, eqn⟩
    · have he := coord_shift b t p i j
      rw [eqn] at he
      by_cases e : j = i
      · subst j; simp at he; linarith
      · simpa [he, e] using (show 0 ≤ coord (b + t) z j from hz₁ j)
    · intro h
      apply hz₂
      rw [← eqn]
      exact (fits_shift C b t p i).2 h
  · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
    refine ⟨fun j ↦ ?_, fun h ↦ hn ((fits_shift C b t p i).1 h)⟩
    rw [coord_shift]
    exact add_nonneg (hp j) (by split <;> positivity)

lemma translate_area (s : Set XY) (v : XY) :
    volume.real ((fun x ↦ x + v) '' s) = volume.real s := by
  have he : (fun x ↦ x + v) '' s = (fun x ↦ x + -v) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x + -v, hx, by simp⟩
  rw [he, Measure.real, measure_preimage_add_right]
  rfl

/-- Exact area of the sum in coordinates where the bounding triangle has all three contacts. -/
theorem area_add_enclosed {C : Set XY} {b t : ℝ} (hc : Convex ℝ C) (hC : IsCompact C)
    (H : Enclosed C b) (ht : 0 ≤ t) :
    volume.real (C + tri t) = volume.real C + b * t + t^2 / 2 := by
  obtain ⟨p, hp, -⟩ := H.touches 0
  have hb : 0 ≤ b := by
    have := (tri_mem b p).mp (H.inside hp)
    linarith [this.1, this.2.1, this.2.2]
  have hzero : tri 0 = {0} := by
    ext p
    rw [tri_mem, mem_singleton_iff, Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero]
    grind
  have base := deficit hc hC H (le_refl (0 : ℝ))
  simp only [add_zero, hzero, Set.add_singleton, image_id'] at base
  have gain := deficit hc hC H ht
  have mv (i : Fin 3) : volume.real (pocket C b (b + t) i) = volume.real (pocket C b b i) := by
    rw [pocket_shift hc H ht, translate_area]
  simp_rw [mv] at gain
  rw [area_tri (add_nonneg hb ht)] at gain
  rw [area_tri hb] at base
  nlinarith

end
end VibeMath.TriangleSum
