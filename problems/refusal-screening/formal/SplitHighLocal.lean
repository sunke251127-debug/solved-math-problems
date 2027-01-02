import SplitHighCount

/-! The complete local probability calculation. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


/-- Lower bounds for a nonleaf pair and a leaf edge respectively.
d ≤ D and X,Y,Z are the two arms and the unused witness points. -/
def twoCost (B h d D X Y Z : ℚ) :=
  headPay h 1 + headPay h 1 + X*tie h D (B-d) + Y*tie h d (B-D) + Z*wind h B

def oneCost (B h D L Z : ℚ) :=
  headPay h L + headPay h 1 + (D-L)*heavy h (B-D) + Z*wind h B

variable [Fintype α] {B : ℕ}

theorem account_arm (p : Panel E T C B) (m : {a,v} ∈ E) :
    headPay (patch C {a,v}).card (omitSet E a v).card +
     headPay (patch C {a,v}).card (omitSet E v a).card +
     (∑ j ∈ arm E v a, side E C a v j) + (∑ j ∈ arm E a v, side E C v a j)
       + (vacant E C a v).card * wind (patch C {a,v}).card B ≤ credit E C {a,v} := by
  have rev : {v,a} ∈ E := by rw [pair_comm];exact m
  have e : vacant E C v a = vacant E C a v := by rw [vacant,vacant,pair_comm v a,union_comm]
  have q := side_split p.tests rev
  rw [e,pair_comm v a] at q
  rw [combined p.cover p.tests m,sum_add_distrib,side_split p.tests m,q]
  linarith only [wind_sum p m]

theorem two_credit (p : Panel E T C B) (m : {a,v} ∈ E)
    (ad : 2 ≤ deg E a) (vd : 2 ≤ deg E v) :
    twoCost B (patch C {a,v}).card (deg E a) (deg E v) (arm E a v).card
        (arm E v a).card (vacant E C a v).card ≤ credit E C {a,v} := by
  have r := tie_sum p (show {v,a} ∈ E by rw [pair_comm];exact m) vd
  rw [pair_comm v a] at r
  refine le_trans ?_ (account_arm p m)
  simp only [twoCost,omitSet,show deg E a ≠ 1 by omega,show deg E v ≠ 1 by omega,
    ↓reduceIte,card_singleton,Nat.cast_one]
  linarith only [r,tie_sum p m ad]

theorem one_credit (p : Panel E T C B) (m : {a,v} ∈ E)
    (ad : deg E a = 1) (vd : 2 ≤ deg E v) :
    oneCost B (patch C {a,v}).card (deg E v) (leaves E v).card
        (vacant E C a v).card ≤ credit E C {a,v} := by
  have z := stem p.cover (show {v,a} ∈ E by rw [pair_comm];exact m)
  have w : arm E a v = ∅ := card_eq_zero.mp (by omega)
  refine le_trans ?_ (account_arm p m)
  simp only [oneCost,omitSet,ad,show deg E v ≠ 1 by omega,↓reduceIte,
    card_singleton,Nat.cast_one,w,sum_empty,add_zero]
  linarith only [leaf_sum p m ad]

end Screening.Split.High
