import SplitList
import SplitFibres

/-! Equivalence for the original hypergraph. The converse is unconditional.
The forward direction isolates the graph estimate as a parameter. -/
namespace Screening.Split.Recovery
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {X T S e f B : Finset α} {x y z : α}
  {H G A : Fam α} {m K s : ℕ} {P : Finset α → Finset α}

def Form (H : Fam α) (T : Finset α) (s : ℕ) :=
  ∃ (X : Finset α) (P : Finset α → Finset α),
    X.card=T.card+best T.card s ∧ Groups X T P (s+2-best T.card s) ∧ Between H X T P

def Rigid (T : Finset α) (s : ℕ) :=
  ∀ {E : Fam α} {w : Finset α → ℕ}, Covered E T w (T.card+s) →
    Score E T w ≤ target T.card s ∧
    (Score E T w = target T.card s → Optimum E T w s)

theorem between_size [Fintype α] (a : Groups X T P m) (b : Between H X T P)
    (cost : X.card+m=K+2) (mp : 2 ≤ m) :
    (unionMin H K).card = X.card+m*(eligible X T).card := by
  refine le_antisymm ?_ (a.support.trans (card_le_card (covers_fan a b cost mp)))
  have sub : unionMin H K ⊆ X ∪ (eligible X T).biUnion P := by
    intro x p
    obtain ⟨S,h,k,w⟩ := mem_unionMin.mp p
    rcases (small_list a b cost mp S).mp ⟨h,k⟩ with rfl|⟨y,_,rfl⟩|⟨e,ep,rfl⟩
    · exact mem_union_left _ (a.sub w)
    · exact mem_union_left _ (mem_erase.mp w).2
    · rcases mem_union.mp w with u|u
      · exact mem_union_left _ (mem_sdiff.mp u).1
      · exact mem_union_right _ (mem_biUnion.mpr ⟨e,ep,u⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl a.size,sum_const,Nat.nsmul_eq_mul,mul_comm]

theorem sufficient [Fintype α] (ht : 3 ≤ T.card) (hs : 1 ≤ s)
    (f : Form H T s) :
    Ranked H 3 ∧ Minimum H T ∧ (unionMin H (T.card+s)).card=target T.card s := by
  obtain ⟨X,P,x,a,b⟩ := f
  refine ⟨between_rank b,between_min a b,?_⟩
  obtain ⟨l,u⟩ := best_range ht hs
  have cap := card_eligible (b:=T.card+s-(s+2-best T.card s)) a.sub a.ht
     (by omega) (by omega)
  unfold target
  rw [between_size a b (by omega : X.card+(s+2-best T.card s)=T.card+s+2) (by omega),
      cap,← group_cost ht l (by omega),groupValue,
      show T.card+s+2-(s+2-best T.card s)=X.card by omega]

theorem necessary [Fintype α] (ht : 3 ≤ T.card) (hs : 1 ≤ s)
    (bound : Rigid T s) (r : Ranked H 3) (q : Minimum H T)
    (eq : target T.card s ≤ (unionMin H (T.card+s)).card) : Form H T s := by
  obtain ⟨G,A,z,I,g,tag,ag,c,h,w⟩ := reduceWitness (K:=T.card+s) r q (by omega) (by omega)
  have sub := keepSupp g
  rw [Nat.sub_add_cancel (show 1 ≤ T.card+s by omega)] at sub
  have score := eq.trans ((card_le_card sub).trans w)
  have o := (bound h).2 (le_antisymm (bound h).1 score)
  have same := eq_of_subset_of_card_le sub (w.trans ((bound h).1.trans eq))
  obtain ⟨size,a,b⟩ := extract c o ht hs
  obtain ⟨lo,hi⟩ := best_range ht hs
  refine ⟨_,_,size,a,?_⟩
  exact transfer a (by omega) (by omega) (by omega) (by omega) r q.1 g tag (b.trans ag)
    (by rw [same])

theorem rigid_iff [Fintype α] (ht : 3 ≤ T.card) (hs : 1 ≤ s) (bound : Rigid T s) :
    (Ranked H 3 ∧ Minimum H T ∧ (unionMin H (T.card+s)).card=target T.card s) ↔
      Form H T s := by
  exact ⟨fun h => necessary ht hs bound h.1 h.2.1 h.2.2.ge,sufficient ht hs⟩

end Screening.Split.Recovery
