import ShoreOrders
import BudSplice

/-! Sufficient intrinsic tests for five three-region rows. The bound on private terminals distinguishes otherwise ambiguous wing sizes. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

open Shores Sections
variable {d e m r : ℕ} {S T X Y : Finset Pt}

def SmallCode (d e r : ℕ) :=
  (d=33 ∧ e=42 ∧ r=2) ∨ (d=42 ∧ e=24 ∧ r=3) ∨ (d=24 ∧ e=24 ∧ r=4) ∨
    (d=33 ∧ e=24 ∧ r=5) ∨ (d=33 ∧ e=33 ∧ r=6)

def ValidPair (u : Capsule) (d e r : ℕ) :=
    18 ≤ u.2.2.count 2 → 1 ≤ u.2.2.count d → 1 ≤ u.2.2.count e →
    (d=e → 2 ≤ u.2.2.count d) →
      u.1=sheet r ∧ (if d=e then u.2.2.count d else u.2.2.count d+u.2.2.count e)≤2

theorem pair_test (h : SmallCode d e r) (u : Capsule) (m : u ∈ album) :
    ValidPair u d e r := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    revert u <;> unfold ValidPair <;> decide +kernel

theorem select_pair (h : SmallCode d e r) (a : Optimal A 10)
    (b : 18≤(read A 2).card) (x : S ∈ read A d) (y : T ∈ read A e) (j : S≠T) :
    Exhibits A (sheet r) ∧ (two A d e).card≤2 := by
  obtain ⟨M,f⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,f⟩
  obtain ⟨u,w,g⟩ := exhibit_entry (D:=D) a
  have v (m : ℕ) : u.2.2.count m=(read A m).card :=
    ((exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally w g m)).symm
  have q := pair_test h u w
  unfold ValidPair at q
  rw [v,v,v] at q
  obtain ⟨t,z⟩ := q b (card_pos.mpr ⟨_,x⟩) (card_pos.mpr ⟨_,y⟩) (by
    rintro rfl; exact one_lt_card.mpr ⟨_,x,_,y,j⟩)
  refine ⟨t ▸ (show Exhibits A u.1 from g),?_⟩
  split at z
  · subst e
    rwa [two_same]
  exact (card_union_le _ _).trans z

theorem small_pair (h : SmallCode d e r) (a : Optimal (A ∪ X ∪ Y) 10)
    (s : Ray (A ∪ X ∪ Y) S X) (t : Ray (A ∪ X ∪ Y) T Y)
    (u : S.Nonempty) (v : T.Nonempty) (j : Disjoint S T)
    (p : Disjoint A X) (q : Disjoint A Y) (n : (S ∪ X).card=d) (z : (T ∪ Y).card=e)
    (b : 18≤(read (A ∪ X ∪ Y) 2).card) :
    Exhibits (A ∪ X ∪ Y) (sheet r) ∧ Shores.Pair d e (A ∪ X ∪ Y) A S T X Y := by
  obtain ⟨l,k⟩ := select_pair h a b (s.here n) (t.here z) (s.split t u j)
  exact ⟨l,make_pair s t u v j p q n z k⟩

end Hex.Honey.Books
