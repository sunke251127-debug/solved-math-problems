import TideSummary
import EstuaryCatalog

/-! Equality of complete profiles implies equality of forcing numbers even when the two drawings have different box sizes. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
open Sections
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ} {g : Sheet}

open Shores

theorem meter_pad {n : ℕ} (hk : 3≤k) (a : Optimal D.A k)
    (b : D.A.card ≤ n) (f : ℕ → ℤ) :
    meter D.A f=∑ m ∈ range (n+1), ((tally D m):ℤ)*f m := by
  simp only [meter,exact_count hk a]
  apply sum_subset (range_mono (Nat.add_le_add_right b 1))
  intro m _ h
  have z : (read D.A m).card=0 := by
    by_contra! r
    obtain ⟨U,u⟩ := card_pos.mp (Nat.pos_of_ne_zero r)
    obtain ⟨rfl,p,s⟩ := mem_read.mp u
    obtain ⟨i,t,w⟩ := (side_iff hk a).mp s
    apply h
    obtain ⟨_,_,R,S,c,rfl⟩ := w
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (D.shore_sub R S)))
  rw [exact_count hk a] at z
  rw [z,Nat.cast_zero,zero_mul]

theorem identify_order (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (t : tally D=tally E) : k=n := by
  have p (f) : meter D.A f=meter E.A f := by
    rw [meter_pad hk a (le_max_left _ E.A.card),meter_pad hn b (le_max_right D.A.card _),t]
  apply recover_order hk a hn b
  rw [totals,totals,Shores.entries,Shores.entries,Shores.regular,Shores.regular,p,p,exact_count hk a,exact_count hn b,t]

end Estuary

end Hex.Honey.Books
