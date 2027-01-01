import TreeTrade
import MeanPairs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Screening.TreeMean
open Screening.TreeTests Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Finset (Test ι)}
  {B : (A → Bool) → Finset (Test ι)} {w q n : ℕ}

noncomputable def clean (A : Finset (Test ι)) :=
  (univ : Finset (ι → Bool)) \ ((A.filter detects).biUnion positives).image Prod.fst

noncomputable def paired (A : Finset (Test ι)) (p : A → Bool) :=
  (clean A).filter (fun x => word A (x,false)=p)

noncomputable def fibre (A : Finset (Test ι)) (p : A → Bool) :=
  (univ : Finset (State ι)).filter (fun z => word A z=p)

theorem clear_answers {x : ι → Bool} (g : x ∈ clean A) (a : Bool)
    (D : A) (d : detects D.val) : ¬hit D.val (x,a) := by
  intro h
  exact (mem_sdiff.mp g).2 (mem_image.mpr ⟨(x,a),mem_biUnion.mpr
    ⟨D.val,mem_filter.mpr ⟨D.property,d⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩)

theorem common_word {p : A → Bool} (z : State ι) (h : z.1 ∈ paired A p) :
    word A z=p := by
  obtain ⟨g,u⟩ := mem_filter.mp h
  refine Eq.trans (word_iff.mpr ?_) u
  intro D hd
  by_cases d : detects D
  · exact iff_of_false (clear_answers g z.2 ⟨D,hd⟩ d) (clear_answers g false ⟨D,hd⟩ d)
  exact insensitive d z.1 _ _

theorem inner_count (p : A → Bool) : 2*(paired A p).card ≤ (fibre A p).card := by
  have h : paired A p ×ˢ (univ : Finset Bool) ⊆ fibre A p := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,common_word _ (mem_product.mp hz).1⟩
  have v := card_le_card h
  rwa [card_product,card_univ,Fintype.card_bool,Nat.mul_comm] at v

theorem knows_pairs (a : two A B (2*Fintype.card ι+2+w) q) (p : A → Bool) :
    knows (B p) (paired A p) := by
  intro x y hx hy h
  have u := common_word x hx
  exact a.2.2 _ _ (word_iff.mp (u.trans (common_word y hy).symm)) (by rwa [u])

theorem cell_size (a : two A B (2*Fintype.card ι+2+w) q) (p : A → Bool) :
    (fibre A p).card ≤ 2^(B p).card := by
  apply binary_count _ id (B p)
  intro x hx y hy h
  have e := (mem_filter.mp hx).2
  apply a.2.2 x y (word_iff.mp (e.trans (mem_filter.mp hy).2.symm))
  rwa [e]

theorem sum_cells (A : Finset (Test ι)) :
    ∑ p, (fibre A p).card = 2^(Fintype.card ι+1) := by
  unfold fibre
  rw [sum_card_fiberwise_eq_card_filter]
  simp [Nat.pow_succ]

theorem sum_paired (A : Finset (Test ι)) :
    ∑ p, (paired A p).card = (clean A).card := by
  unfold paired
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem split_total (e : A.card+n=Fintype.card ι) :
    ∑ p, (fibre A p).card = Fintype.card (A → Bool)*(2*2^n) := by
  rw [sum_cells,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,← e,
    Nat.pow_succ,Nat.pow_add,Nat.mul_comm 2,← Nat.mul_assoc]

theorem pristine (e : A.filter detects = ∅) (p : A → Bool) :
    (fibre A p).card=2*(paired A p).card := by
  have h : fibre A p ⊆ paired A p ×ˢ (univ : Finset Bool) := by
    intro z hz
    refine mem_product.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,mem_univ _⟩
    · simp [clean,e]
    have v := (mem_filter.mp hz).2
    refine Eq.trans (word_iff.mpr ?_) v
    intro D hd
    have d : ¬detects D := fun u => by
      have y : D ∈ A.filter detects := mem_filter.mpr ⟨hd,u⟩
      simp [e] at y
    exact insensitive d z.1 false z.2
  have k := card_le_card h
  rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm] at k
  exact Nat.le_antisymm k (inner_count _)

end Screening.TreeMean
