import OddBooks
import CutObserve
import ShoreBuild

/-! Two equal detached parts of size 33 or 37 completely identify the corresponding weighted tree at order ten. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

open Sections Shores
variable {m r : ℕ}

def TwinSize (m r : ℕ) := (m=33 ∧ r=6) ∨ (m=37 ∧ r=30)

theorem twin_test (h : TwinSize m r) (u : Capsule) (v : u ∈ album) :
    u.2.2.count m ≤ 2 ∧ (2≤u.2.2.count m ↔ u.1=sheet r) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert u <;> decide +kernel

theorem twin_read (h : TwinSize m r) (a : Optimal A 10) :
    (read A m).card≤2 ∧ (2≤(read A m).card ↔ Exhibits A (sheet r)) := by
  obtain ⟨M,b⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,b⟩
  obtain ⟨u,w,g⟩ := exhibit_entry (D:=D) a
  have f : (read A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) a m).trans (entry_tally w g m)
  rw [f]
  obtain ⟨q,j⟩ := twin_test h u w
  exact ⟨q,j.trans ⟨fun y => y ▸ (show Exhibits A u.1 from g),
    fun l => unique_frame g l (Congruent.refl _)⟩⟩

theorem twin_assembly {S T X Y : Finset Pt} (h : TwinSize m r)
    (a : Optimal (A ∪ X ∪ Y) 10) (s : Ray (A ∪ X ∪ Y) S X) (t : Ray (A ∪ X ∪ Y) T Y)
    (u : S.Nonempty) (v : T.Nonempty) (j : Disjoint S T)
    (p : Disjoint A X) (q : Disjoint A Y) (n : (S ∪ X).card=m) (z : (T ∪ Y).card=m) :
    Exhibits (A ∪ X ∪ Y) (sheet r) ∧ Shores.Pair m m (A ∪ X ∪ Y) A S T X Y := by
  obtain ⟨f,b⟩ := twin_read h a
  have r := make_pair s t u v j p q n z (by rw [two_same];exact f)
  refine ⟨b.mp ?_,r⟩
  rw [← two_same,r.found,card_insert_of_notMem (by simpa only [mem_singleton] using r.ne),
    card_singleton]

end Hex.Honey.Books
