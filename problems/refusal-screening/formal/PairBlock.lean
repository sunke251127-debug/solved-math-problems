import PairPerm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-! A wholly finite replacement for the short time-interval argument.
A nonmember k-set B has an outside blocker of size at most 2^k n. -/
namespace Screening.Pairs
open Finset Equiv
abbrev Fam (α : Type) := Finset (Finset α)
abbrev Triple (α : Type) := Finset α × α × α
variable {α : Type} [LinearOrder α] {F : Fam α} {C : Finset α → Finset α}
variable {k n : ℕ} {e g B : Finset α} {x y : α}

structure Sys (F : Fam α) (C : Finset α → Finset α) (k n : ℕ) : Prop where
  size : ∀ e ∈ F, e.card = k
  sep : ∀ e ∈ F, Disjoint e (C e)
  meet : ∀ e ∈ F, ∀ g ∈ F, e ≠ g → ∃ v ∈ g, v ∈ C e
  width : ∀ e ∈ F, (e ∪ C e).card ≤ n

def rep (e : Finset α) (y x : α) := insert x (e.erase y)

theorem Sys.outside (s : Sys F C k n) (bc : B.card = k) (bn : B ∉ F) :
    ∃ V : Finset α, V.card ≤ 2^k*n ∧ ∀ g ∈ F, ∃ z ∈ g, z ∈ V ∧ z ∉ B := by
  classical
  have pick : ∀ T : Finset α, ∃ U : Finset α, U.card ≤ n ∧
      ∀ g ∈ F, g ∩ B = T → ∃ z ∈ g, z ∈ U ∧ z ∉ B := by
    intro T
    by_cases yes : ∃ f ∈ F, f ∩ B = T
    · obtain ⟨f,fm,eq⟩ := yes
      refine ⟨f ∪ C f,s.width f fm,?_⟩
      intro g gm geq
      by_cases fg : f = g
      · subst g
        obtain ⟨z,zm,zn⟩ := differ ((s.size f fm).trans bc.symm)
          (by rintro rfl; contradiction)
        exact ⟨z,zm,mem_union_left _ zm,zn⟩
      obtain ⟨z,zm,zc⟩ := s.meet f fm g gm fg
      refine ⟨z,zm,mem_union_right _ zc,fun zb => ?_⟩
      have h : z ∈ f ∩ B := by rw [eq,← geq]; exact mem_inter.mpr ⟨zm,zb⟩
      exact disjoint_left.mp (s.sep f fm) (mem_inter.mp h).1 zc
    · exact ⟨∅,by simp,fun g gm h => (yes ⟨g,gm,h⟩).elim⟩
  choose U hu using pick
  refine ⟨B.powerset.biUnion U,?_,?_⟩
  · calc
      _ ≤ ∑ T ∈ B.powerset, (U T).card := card_biUnion_le
      _ ≤ ∑ _ ∈ B.powerset, n := sum_le_sum fun T _ => (hu T).1
      _ = _ := by simp [bc]
  · intro g gm
    obtain ⟨z,zm,zu,zn⟩ := (hu (g ∩ B)).2 g gm rfl
    exact ⟨z,zm,mem_biUnion.mpr ⟨g ∩ B,mem_powerset.mpr inter_subset_right,zu⟩,zn⟩

variable [Fintype α]

noncomputable def defects (F : Fam α) (C : Finset α → Finset α) : Finset (Triple α) :=
  univ.filter fun p => p.1 ∈ F ∧ p.2.1 ∈ p.1 ∧ p.2.2 ∈ C p.1 ∧
    rep p.1 p.2.1 p.2.2 ∉ F

@[simp] theorem mem_defect :
    (e,y,x) ∈ defects F C ↔ e ∈ F ∧ y ∈ e ∧ x ∈ C e ∧ rep e y x ∉ F := by simp [defects]

structure Hit (F : Fam α) (C : Finset α → Finset α) (p : Triple α) (π : Perm α) : Prop where
  latest : Last π p.1 p.2.1
  early : π p.2.2 < π p.2.1
  only : ∀ z ∈ C p.1, π z ≤ π p.2.1 → z = p.2.2
  first : ∀ g ∈ F, ∃ z ∈ g, π p.2.1 ≤ π z

def lossK (k : ℕ) := k * ((2^k+1)^(k+1) * (k+1))

theorem Sys.hitMany (s : Sys F C k n) (em : e ∈ F) (ym : y ∈ e)
    (xm : x ∈ C e) (bad : rep e y x ∉ F) :
    Fintype.card (Perm α) ≤ ((2^k+1)^(k+1) * (k+1)) * n^(k+1) *
          (tests (Hit F C (e,y,x))).card := by
  have xn : x ∉ e := fun h => disjoint_left.mp (s.sep e em) h xm
  have ne : x ≠ y := by rintro rfl; contradiction
  have ec := s.size e em
  have bc : (rep e y x).card = k := by
    unfold rep
    rw [card_insert_of_notMem (by simp [xn]),card_erase_of_mem ym]
    have p := card_pos.mpr ⟨y,ym⟩
    omega
  obtain ⟨V,vc,hit⟩ := s.outside bc bad
  let A := insert x e
  let W := V ∪ (e ∪ C e)
  have am : A ⊆ W := insert_subset (mem_union_right _ (mem_union_right _ xm))
    (subset_union_left.trans subset_union_right)
  have ac : A.card=k+1 := by simp [A,xn,ec]
  have wc : W.card ≤ (2^k+1)*n := by
    rw [add_mul,one_mul]
    exact (card_union_le ..).trans (Nat.add_le_add vc (s.width e em))
  have ay : y ∈ A := mem_insert_of_mem ym
  have sb : flagged A W y ⊆ tests (Hit F C (e,y,x)) := by
    intro π pm
    obtain ⟨f,l⟩ := mem_tests.mp pm
    refine mem_tests.mpr ⟨fun z m => l z (mem_insert_of_mem m),
      lt_of_le_of_ne (l x (mem_insert_self ..)) (fun eq => ne (π.injective eq)),?_,?_⟩
    · intro z zm le
      by_contra zn
      have na : z ∉ A := by
        intro h
        rcases mem_insert.mp h with h|h
        · exact zn h
        · exact disjoint_left.mp (s.sep e em) h zm
      exact (not_lt.mpr le) (f y ay z (mem_union_right _ (mem_union_right _ zm)) na)
    · intro g gm
      obtain ⟨z,zm,zv,zn⟩ := hit g gm
      refine ⟨z,zm,?_⟩
      by_cases zy : z = y
      · subst z; exact le_rfl
      have na : z ∉ A := fun h => zn (by
        rcases mem_insert.mp h with h|h
        · subst z; exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_erase.mpr ⟨zy,h⟩))
      exact (f y ay z (mem_union_left _ zv) na).le
  have eq := countFlag am ay
  rw [ac] at eq
  rw [← eq,show ((2^k+1)^(k+1) * (k+1)) * n^(k+1) =
      ((2^k+1)*n)^(k+1) * (k+1) by rw [mul_pow,mul_right_comm]]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _
    ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left wc _))) (card_le_card sb)

end Screening.Pairs
