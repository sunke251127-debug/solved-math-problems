import CrestJoin

/-! The same four-value test works for each of four choices of indices. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 38000000
set_option synthInstance.maxSize 16384

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

open Books.Sections Books.Trio

def Members (P : ℕ → Prop) :=
  (((P 1 ∨ P 2 ∨ P 3) ∨ P 4 ∨ P 5 ∨ P 6) ∨ P 28 ∨ P 30) ∨
    P 14 ∨ P 16 ∨ P 22 ∨ P 10 ∨ P 19 ∨ P 8 ∨ P 9 ∨ P 18 ∨ P 7 ∨ P 15 ∨ P 17 ∨ P 21 ∨ P 23

theorem twenty_one_iff : Combined fullRows A ↔ Members (fun i => OfTree i A) := by
  rw [Combined,EightTrees,MinimalTen.iff,FirstSix,fullRows,bothRows,insert_row,insert_row,
    insert_row,insert_row,insert_row,group_more,maximal_iff]
  rfl

def Test (a b c d : ℕ) : Prop := a=b ∧ (a=1 → c+d=1)

theorem good_test (u : Capsule) (k : u ∈ album) (r : m=24 ∨ m=64) (s : n=29 ∨ n=59) :
    Members (fun i => u.1=sheet i) ↔
      Test (u.2.2.count 37) (u.2.2.count 51) (u.2.2.count m) (u.2.2.count n) := by
  rcases r with rfl|rfl <;> rcases s with rfl|rfl <;>
    revert u <;> simp only [Members,Test] <;> decide +kernel

theorem four_values (o : Optimal A 10) (r : m=24 ∨ m=64) (s : n=29 ∨ n=59) :
    Combined fullRows A ↔ Test (read A 37).card (read A 51).card (read A m).card (read A n).card := by
  obtain ⟨M,b⟩ := o.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr o.1,b⟩
  obtain ⟨u,h,g⟩ := exhibit_entry (D:=D) o
  have f (m) : (read A m).card=u.2.2.count m :=
    (exact_count (D:=D) (by decide : 3≤10) o m).trans (entry_tally h g m)
  have q : (fun i => OfTree i A)=(fun i => u.1=sheet i) := by
    funext i
    exact propext ⟨fun x => unique_frame g x (Congruent.refl _),
      fun x => by change Exhibits A (sheet i);rw [← x];exact g⟩
  rw [twenty_one_iff,q,f,f,f,f]
  exact good_test u h r s

end Completion

end Hex.Honey.Grow.Saddle.Gauge
