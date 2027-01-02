import SplitRigidity
import SplitThreeTight
import SplitExact
import SplitWide

/-! Unconditional classification in the three fully formalized ranges.
All quantifiers on H concern the original rank-at-most-three family. -/
namespace Screening.Split.Recovery
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {X T S e f B : Finset α} {x y z : α}
  {H G A : Fam α} {m K s : ℕ} {P : Finset α → Finset α}

def Window (t s : ℕ) : Prop :=
  1 ≤ s ∧ (t=3 ∨ (97 ≤ t ∧ t ≤ 2*s) ∨ (4 ≤ t ∧ 7*t ≤ 4*(s+2)))

theorem window_rigid [Fintype α] (w : Window T.card s) : Rigid T s := by
  intro E m h
  rcases w with ⟨hs,p|⟨lo,u⟩|⟨lo,u⟩⟩
  · exact Three.prescribed hs p h
  · exact prescribed h lo u
  · exact Wide.prescribed h lo u

theorem classification [Fintype α] (w : Window T.card s) :
    (Ranked H 3 ∧ Minimum H T ∧ (unionMin H (T.card+s)).card=target T.card s) ↔
      Form H T s :=
  rigid_iff (by unfold Window at w;omega) w.1 (window_rigid w)

theorem certified {t : ℕ} (w : Window t s) :
    (∀ {β : Type} [Fintype β] [LinearOrder β] {F : Fam β} {Q : Finset β},
      Ranked F 3 → Minimum F Q → Q.card=t →
      (unionMin F (t+s)).card ≤ target t s ∧
      ((unionMin F (t+s)).card=target t s ↔ Form F Q s)) ∧
    (∃ (F : Fam (Fin (target t s))) (Q : Finset (Fin (target t s))),
      Ranked F 3 ∧ Minimum F Q ∧ Q.card=t ∧
      (unionMin F (t+s)).card=target t s) := by
  have ht : 3 ≤ t := by unfold Window at w;omega
  refine ⟨?_,attained ht w.1⟩
  intro β _ _ F Q r q eq
  subst t
  refine ⟨liftBound r q (by omega) (by omega) _
    (fun _ _ h => (window_rigid w h).1),?_⟩
  exact ⟨fun z => (classification w).mp ⟨r,q,z⟩,
    fun f => ((classification w).mpr f).2.2⟩

end Screening.Split.Recovery
