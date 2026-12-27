import DoubleRebate
import ColdBounds

/-! Neither smaller type of exceptional region can be extremal. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {G U R I : Finset D.Gate} {c : ℕ}

theorem four_strict (a : 6 ≤ (D.cold i).card) (p : (D.zeroPorts i).card=4)
    (w : (D.figures i).q=4) (q : K ⊆ D.joint i) :
    2*(Y K.card 2).sum < D.cornerSum i K := by
  have b : (D.joint i).card ≤ (D.figures i).q := card_le_card (filter_subset ..)
  have g : D.zeroPorts i=D.joint i := eq_of_subset_of_card_le (D.zero_sub _) (by omega)
  have l := (Nat.mul_le_mul_right _ a).trans (D.cold_bound i K)
  rw [D.baseline_eq q,p,g,inter_eq_left.mpr q,sdiff_eq_empty_iff_subset.mpr q,card_empty] at l
  exact (four_odd _ ((card_le_card q).trans (by omega))).trans_le l

theorem six_strict (a : D.MiddleRows i) (p : (D.zeroPorts i).card=2)
    (q : K ⊆ D.joint i) : 2*(Y K.card 1).sum < D.cornerSum i K := by
  have u : (K ∩ D.zeroPorts i).card ≤ 2 :=
    (card_le_card inter_subset_right).trans p.le
  by_cases g : K ⊆ D.zeroPorts i
  · have l := D.two_only a p g
    rw [D.baseline_eq q,p,inter_eq_left.mpr g,sdiff_eq_empty_iff_subset.mpr g,card_empty] at l
    have := two_odd _ ((card_le_card g).trans p.le)
    omega
  have d : 1 ≤ (K \ D.zeroPorts i).card :=
    card_pos.mpr (sdiff_nonempty.mpr g)
  have l := D.light_bound a K
  rw [D.baseline_eq q,p] at l
  have h := two_odd_extra _ _ u d
  rw [add_comm,card_sdiff_add_card_inter] at h
  omega

end Hex.Honey.World
