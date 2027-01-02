import SplitArithmetic
import SplitReplays
import SplitDirect

/-! The full middle range. The two additional endpoints t=3 and 2s=t are included. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

open Screening.Split.Recovery Screening.Split.Packet

theorem complete : Complete := by
  intro b o
  cases b <;> cases o
  · exact checked10
  · exact checked11
  · exact checked20
  · exact checked21
  · exact checked30
  · exact checked31
  · exact checked40
  · exact checked41
  · exact checked50
  · exact checked51
  · exact checked60
  · exact checked61

theorem arithmetic (t s : ℕ) (ht : 4 ≤ t) (hs : t ≤ 2*s) : ∃ r, Prices r t s :=
  every_price complete t s ht hs

theorem scalar : Scalar := fun t s ht _ hs _ => arithmetic t s ht hs

theorem rigid [Fintype α] (ht : 3 ≤ t) (low : 1 ≤ s)
    (region : t=3 ∨ t ≤ 2*s) (size : T.card=t) : Rigid T s :=
  prescribed scalar ht low region size

theorem middle (ht : 3 ≤ t) (low : 1 ≤ s)
    (region : t=3 ∨ t ≤ 2*s) :
    (∀ {β : Type} [Fintype β] [LinearOrder β] {F : Fam β} {Q : Finset β},
      Ranked F 3 → Minimum F Q → Q.card=t →
      (unionMin F (t+s)).card ≤ target t s ∧
      ((unionMin F (t+s)).card=target t s ↔ Form F Q s)) ∧
    (∃ (F : Fam (Fin (target t s))) (Q : Finset (Fin (target t s))),
      Ranked F 3 ∧ Minimum F Q ∧ Q.card=t ∧
      (unionMin F (t+s)).card=target t s) := by
  exact from_scalar scalar ht low region

end Screening.Split.Direct
