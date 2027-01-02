import SplitMinimumCase
import SplitRigidity
import SplitThreeTight

/-! The entire reduction from the rank-three problem to a scalar inequality.
The scalar comparison is an explicit hypothesis of this file. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

open Screening.Split.Recovery

/-- A numerical hypothesis. There are no graph or set parameters.
The coefficient certificate in Section 8 proves more than this range. -/
def Scalar : Prop :=
  ∀ t s : ℕ, 4 ≤ t → t < 80 → t ≤ 2*s → 4*(s+2) < 7*t → ∃ r, Prices r t s

theorem prescribed [Fintype α] (num : Scalar) (ht : 3 ≤ t) (low : 1 ≤ s)
    (region : t = 3 ∨ t ≤ 2*s) (size : T.card=t) : Rigid T s := by
  induction t generalizing T s with
  | zero => omega
  | succ t ih =>
    intro E m h
    by_cases eq : t+1=3
    · exact Three.prescribed low (by omega) h
    have four : 4 ≤ T.card := by omega
    have ha : T.card ≤ 2*s := by omega
    by_cases wide : 7*T.card ≤ 4*(s+2)
    · exact Wide.prescribed h four wide
    by_cases q : Minimum E T
    · by_cases big : 80 ≤ T.card
      · exact minimum_bound h q big ha
      obtain ⟨r,p⟩ := num T.card s four (by omega) ha (by omega)
      exact minimum_case h q four ha p
    obtain ⟨R,n,u,w⟩ := smaller h q
    rw [show T.card+s=R.card+(s+1) by omega] at u
    have a := (ih (T:=R) (s:=s+1) (by omega) (by omega) (by omega) (by omega) u).1
    have b := cover_gain (by omega : 3 ≤ t) (show t+1 ≤ 2*s by omega)
    rw [show R.card=t by omega] at a
    rw [size]
    have z : Score E T m < target (t+1) s := by omega
    exact ⟨z.le,fun e => (z.ne e).elim⟩

theorem from_scalar (num : Scalar) (ht : 3 ≤ t) (low : 1 ≤ s)
    (region : t=3 ∨ t ≤ 2*s) :
    (∀ {β : Type} [Fintype β] [LinearOrder β] {F : Fam β} {Q : Finset β},
      Ranked F 3 → Minimum F Q → Q.card=t →
      (unionMin F (t+s)).card ≤ target t s ∧
      ((unionMin F (t+s)).card=target t s ↔ Form F Q s)) ∧
    (∃ (F : Fam (Fin (target t s))) (Q : Finset (Fin (target t s))),
      Ranked F 3 ∧ Minimum F Q ∧ Q.card=t ∧
      (unionMin F (t+s)).card=target t s) := by
  refine ⟨?_,attained ht low⟩
  intro β _ _ F Q r q eq
  have rigid : Rigid Q s := by
    intro E w h
    exact prescribed num ht low region eq h
  subst t
  refine ⟨liftBound r q (by omega) (by omega) _
      (fun _ _ h => (rigid h).1),?_⟩
  exact ⟨fun z => necessary ht low rigid r q z.ge,
    fun f => (sufficient ht low f).2.2⟩

end Screening.Split.Direct
