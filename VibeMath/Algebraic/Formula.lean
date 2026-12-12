module

public import VibeMath.Algebraic.Signs

/-!
# Translating rational formulas into polynomial sign tests

A branch records a numerator and a strictly positive denominator. The caller
specifies the tests needed on this pair. Branches for inverses handle zero
explicitly, and maxima compare cross products. All data are finite.
-/

@[expose] public section
namespace VibeMath.Algebraic
noncomputable section

variable {R Z : Type*} [CommRing R] {ρ : Z → R →+* ℝ} {f g : Z → ℝ}

structure FractionAt (φ : R →+* ℝ) (x : ℝ) (a b : R) : Prop where
  pos : 0 < φ b
  eq : x = φ a / φ b

structure Formula (ρ : Z → R →+* ℝ) (f : Z → ℝ) where
  visit : (R → R → Finset R) → Finset R
  spec : ∀ k x y, Agree (visit k) (ρ x) (ρ y) →
    ∃ a b, FractionAt (ρ x) (f x) a b ∧ FractionAt (ρ y) (f y) a b ∧
      Agree (k a b) (ρ x) (ρ y)

structure Decision (ρ : Z → R →+* ℝ) (P : Z → Prop) where
  tests : Finset R
  spec : ∀ x y, Agree tests (ρ x) (ρ y) → (P x ↔ P y)

namespace FractionAt
variable {φ : R →+* ℝ} {a b c d : R} {x y : ℝ}

theorem add (h : FractionAt φ x a b) (k : FractionAt φ y c d) :
    FractionAt φ (x + y) (a * d + c * b) (b * d) := by
  refine ⟨by rw [map_mul]; exact mul_pos h.pos k.pos, ?_⟩
  rw [h.eq, k.eq, map_add, map_mul, map_mul, map_mul]
  field_simp [h.pos.ne', k.pos.ne']

theorem mul (h : FractionAt φ x a b) (k : FractionAt φ y c d) :
    FractionAt φ (x * y) (a * c) (b * d) := by
  refine ⟨by rw [map_mul]; exact mul_pos h.pos k.pos, ?_⟩
  rw [h.eq, k.eq, map_mul, map_mul, div_mul_div_comm]

theorem inv (h : FractionAt φ x a b) (hn : φ a ≠ 0) :
    FractionAt φ x⁻¹ (b * a) (a * a) := by
  refine ⟨by rw [map_mul]; exact mul_self_pos.mpr hn, ?_⟩
  rw [h.eq, inv_div, map_mul, map_mul]
  field_simp

theorem inv_zero (h : FractionAt φ x a b) (hz : φ a = 0) :
    FractionAt φ x⁻¹ 0 1 := by
  exact ⟨by simp, by simp [h.eq, hz]⟩

theorem compare (h : FractionAt φ x a b) (k : FractionAt φ y c d) :
    y ≤ x ↔ 0 ≤ φ (a * d - c * b) := by
  rw [h.eq, k.eq, div_le_div_iff₀ k.pos h.pos, map_sub, map_mul, map_mul, sub_nonneg]

theorem signs (h : FractionAt φ x a b) : Same x (φ a) := by
  rw [h.eq]
  exact Same.div_pos_right _ h.pos

end FractionAt

namespace Formula

def congr (hf : Formula ρ f) (e : ∀ z, f z = g z) : Formula ρ g := (funext e) ▸ hf

def atom (ρ : Z → R →+* ℝ) (a : R) : Formula ρ (fun z ↦ ρ z a) where
  visit k := k a 1
  spec _ _ _ h := ⟨a, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, h⟩

def zero (ρ : Z → R →+* ℝ) : Formula ρ (fun _ ↦ 0) :=
  (atom ρ 0).congr fun _ ↦ map_zero _

def one (ρ : Z → R →+* ℝ) : Formula ρ (fun _ ↦ 1) :=
  (atom ρ 1).congr fun _ ↦ map_one _

def int (ρ : Z → R →+* ℝ) (a : ℤ) : Formula ρ (fun _ ↦ (a : ℝ)) :=
  (atom ρ (a : R)).congr fun _ ↦ map_intCast _ a

def two (ρ : Z → R →+* ℝ) : Formula ρ (fun _ ↦ 2) := (int ρ 2).congr fun _ ↦ by norm_num

def add (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ f z + g z) where
  visit k := hf.visit fun a b ↦ hg.visit fun c d ↦ k (a * d + c * b) (b * d)
  spec k x y h := by
    obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
    obtain ⟨c, d, hx', hy', hb⟩ := hg.spec _ x y ha
    exact ⟨_, _, hx.add hx', hy.add hy', hb⟩

def mul (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ f z * g z) where
  visit k := hf.visit fun a b ↦ hg.visit fun c d ↦ k (a * c) (b * d)
  spec k x y h := by
    obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
    obtain ⟨c, d, hx', hy', hb⟩ := hg.spec _ x y ha
    exact ⟨_, _, hx.mul hx', hy.mul hy', hb⟩

def neg (hf : Formula ρ f) : Formula ρ (fun z ↦ -f z) :=
  ((int ρ (-1)).mul hf).congr fun _ ↦ by simp

def sub (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ f z - g z) :=
  (hf.add hg.neg).congr fun _ ↦ (sub_eq_add_neg _ _).symm

def sq (hf : Formula ρ f) : Formula ρ (fun z ↦ f z ^ 2) :=
  (hf.mul hf).congr fun _ ↦ (pow_two _).symm

variable {ι : Type*} {F : ι → Z → ℝ}

def listSum (h : ∀ i, Formula ρ (F i)) (s : List ι) :
    Formula ρ (fun z ↦ (s.map fun i ↦ F i z).sum) := by
  induction s with
  | nil => exact (zero ρ).congr (by simp)
  | cons i _ ih => exact ((h i).add ih).congr (by simp)

def listProd (h : ∀ i, Formula ρ (F i)) (s : List ι) :
    Formula ρ (fun z ↦ (s.map fun i ↦ F i z).prod) := by
  induction s with
  | nil => exact (one ρ).congr (by simp)
  | cons i _ ih => exact ((h i).mul ih).congr (by simp)

def sum [Fintype ι] (h : ∀ i, Formula ρ (F i)) : Formula ρ (fun z ↦ ∑ i, F i z) :=
  (listSum h Finset.univ.toList).congr fun _ ↦ Finset.sum_map_toList _ _

def prod [Fintype ι] (h : ∀ i, Formula ρ (F i)) : Formula ρ (fun z ↦ ∏ i, F i z) :=
  (listProd h Finset.univ.toList).congr fun _ ↦ Finset.prod_map_toList _ _

variable [DecidableEq R]

def inv (hf : Formula ρ f) : Formula ρ (fun z ↦ (f z)⁻¹) where
  visit k := hf.visit fun a b ↦ insert a (k 0 1 ∪ k (b * a) (a * a))
  spec k x y h := by
    obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
    have hs := (ha a (Finset.mem_insert_self _ _)).zero
    have hb := ha.mono (Finset.subset_insert _ _)
    by_cases hz : ρ x a = 0
    · exact ⟨_, _, hx.inv_zero hz, hy.inv_zero (hs.mp hz), hb.left⟩
    · exact ⟨_, _, hx.inv hz, hy.inv (mt hs.mpr hz), hb.right⟩

def div (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ f z / g z) :=
  (hf.mul hg.inv).congr fun _ ↦ (div_eq_mul_inv _ _).symm

def max (hf : Formula ρ f) (hg : Formula ρ g) : Formula ρ (fun z ↦ Max.max (f z) (g z)) where
  visit k := hf.visit fun a b ↦ hg.visit fun c d ↦ insert (a * d - c * b) (k a b ∪ k c d)
  spec k x y h := by
    obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
    obtain ⟨c, d, hx', hy', hb⟩ := hg.spec _ x y ha
    have hs := (hb _ (Finset.mem_insert_self _ _)).nonneg
    have he := (hx.compare hx').trans (hs.trans (hy.compare hy').symm)
    have hc := hb.mono (Finset.subset_insert _ _)
    by_cases hz : g x ≤ f x
    · rw [max_eq_left hz, max_eq_left (he.mp hz)]
      exact ⟨a, b, hx, hy, hc.left⟩
    · rw [max_eq_right (le_of_not_ge hz), max_eq_right (le_of_not_ge (mt he.mpr hz))]
      exact ⟨c, d, hx', hy', hc.right⟩

def signTests (hf : Formula ρ f) := hf.visit fun a _ ↦ {a}

omit [DecidableEq R] in
theorem same (hf : Formula ρ f) (x y : Z) (h : Agree hf.signTests (ρ x) (ρ y)) :
    Same (f x) (f y) := by
  obtain ⟨a, b, hx, hy, ha⟩ := hf.spec _ x y h
  exact hx.signs.trans ((ha a (Finset.mem_singleton_self _)).trans hy.signs.symm)

def neZero (hf : Formula ρ f) : Decision ρ (fun z ↦ f z ≠ 0) :=
  ⟨hf.signTests, fun x y h ↦ (hf.same x y h).zero.not⟩

def nonneg (hf : Formula ρ f) : Decision ρ (fun z ↦ 0 ≤ f z) :=
  ⟨hf.signTests, fun x y h ↦ (hf.same x y h).nonneg⟩

def le (hf : Formula ρ f) (hg : Formula ρ g) : Decision ρ (fun z ↦ f z ≤ g z) :=
  ⟨(hg.sub hf).signTests, fun x y h ↦ sub_nonneg.symm.trans
    (((hg.sub hf).same x y h).nonneg.trans sub_nonneg)⟩

end Formula

namespace Decision
variable {P Q : Z → Prop}

def congr (hp : Decision ρ P) (h : ∀ z, P z ↔ Q z) : Decision ρ Q :=
  ⟨hp.tests, fun x y ha ↦ (h x).symm.trans ((hp.spec x y ha).trans (h y))⟩

variable [DecidableEq R] {ι : Type*} {F : ι → Z → Prop}

def and (hp : Decision ρ P) (hq : Decision ρ Q) : Decision ρ (fun z ↦ P z ∧ Q z) :=
  ⟨hp.tests ∪ hq.tests, fun x y h ↦ and_congr (hp.spec x y h.left) (hq.spec x y h.right)⟩

def imp (hp : Decision ρ P) (hq : Decision ρ Q) : Decision ρ (fun z ↦ P z → Q z) :=
  ⟨hp.tests ∪ hq.tests, fun x y h ↦ imp_congr (hp.spec x y h.left) (hq.spec x y h.right)⟩

def allIn (s : Finset ι) (h : ∀ i, Decision ρ (F i)) :
    Decision ρ (fun z ↦ ∀ i ∈ s, F i z) where
  tests := s.biUnion fun i ↦ (h i).tests
  spec x y ha := by
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ (h i).spec x y ?_
    exact ha.mono (fun _ ht ↦ Finset.mem_biUnion.mpr ⟨i, hi, ht⟩)

def all [Fintype ι] (h : ∀ i, Decision ρ (F i)) : Decision ρ (fun z ↦ ∀ i, F i z) :=
  (allIn Finset.univ h).congr fun _ ↦ by simp

end Decision
end
end VibeMath.Algebraic
