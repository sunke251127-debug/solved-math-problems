import PeakCases
import DistinctMass

/-! Bounds for all corners at a node with two or three units of slack. -/
namespace Hex.Honey.Branch

theorem initial_price {c y a b : ℕ}
    (z : (c=2 ∧ a=4 ∧ b=35) ∨ (c=2 ∧ a=8 ∧ b=70) ∨
      (c=4 ∧ a=4 ∧ b=13) ∨ (c=4 ∧ a=8 ∧ b=10) ∨ (c=6 ∧ a=8 ∧ b=13))
    (p : y≤c) : a*(Y y (c/2)).sum < b*baseWeight c y 0 := by
  rcases z with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals
    have h : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (absurd p (by decide)) | decide +kernel

theorem nonpeak_price {c y a b : ℕ} (x : ℕ)
    (z : (c=2 ∧ a=4 ∧ b=35) ∨ (c=2 ∧ a=8 ∧ b=70) ∨
      (c=4 ∧ a=4 ∧ b=13) ∨ (c=4 ∧ a=8 ∧ b=10) ∨ (c=6 ∧ a=8 ∧ b=13))
    (p : y≤c) : a*(Y (y+x) (c/2)).sum < b*baseWeight c y x := by
  induction x with
  | zero => exact initial_price z p
  | succ x ih =>
    have w : baseWeight c y (x+1)=baseWeight c y x*14 := by
      rw [baseWeight,baseWeight,pow_succ,← mul_assoc]
    rw [← add_assoc,w,← mul_assoc]
    have f := Nat.mul_le_mul_left a (slow (c/2) (y+x))
    rw [mul_comm 14,← mul_assoc] at f
    exact f.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))

end Hex.Honey.Branch
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


def Crown (i : D.Area) (K : Finset D.Gate) :=
  D.zeroPorts i=∅ ∧ (D.rows i).card=64*2^D.fee i ∧ D.UniqueOn K

def Central (i : D.Area) (K : Finset D.Gate) :=
  Attains (D.cornerSum i K) (2^D.fee i*(Y K.card ((D.zeroPorts i).card/2)).sum) (D.Crown i K)

theorem nonpeak (q : K ⊆ D.joint i) {c a b : ℕ}
    (h : (D.zeroPorts i).card=c) (e : 2^D.fee i=a) (u : b ≤ (D.cold i).card)
    (z : (c=2 ∧ a=4 ∧ b=35) ∨ (c=2 ∧ a=8 ∧ b=70) ∨
      (c=4 ∧ a=4 ∧ b=13) ∨ (c=4 ∧ a=8 ∧ b=10) ∨ (c=6 ∧ a=8 ∧ b=13)) :
    D.Central i K := by
  have v := D.cold_bound i K
  have f : 0<c := by omega
  have l : ¬D.Crown i K := fun w => by rw [w.1,card_empty] at h;omega
  have g : (K ∩ D.zeroPorts i).card≤c :=
    (card_le_card inter_subset_right).trans_eq h
  rw [D.baseline_eq q,h] at v
  have p := (nonpeak_price (K \ D.zeroPorts i).card z g).trans_le
    ((Nat.mul_le_mul_right _ u).trans v)
  rw [add_comm,card_sdiff_add_card_inter] at p
  rw [Central,h,e]
  exact ⟨p.le,iff_of_false p.ne' l⟩

theorem beyond_strict {scale} (pos : 0<scale) (a : D.Beyond i scale) (p : D.zeroPorts i=∅)
    (q : K ⊆ D.joint i) : 2*scale*(Y K.card 0).sum < D.cornerSum i K := by
  obtain ⟨m,e,b⟩ := a
  by_cases n : 2 ≤ K.card
  · have h := D.cold_bound i K
    rw [D.baseline_eq q,p] at h
    simp only [inter_empty,card_empty,sdiff_empty,baseWeight,Nat.sub_zero,pow_zero,one_mul] at h
    have y := Nat.mul_lt_mul_of_pos_right (wide_price _ n) pos
    rw [mul_right_comm,mul_right_comm 108] at y
    exact y.trans_le ((Nat.mul_le_mul_right _ m).trans h)
  rw [D.no_odd q p]
  rcases (show K.card=0 ∨ K.card=1 by omega) with h|h
  · rw [card_eq_zero.mp h,D.cash,card_empty,show (Y 0 0).sum=64 by decide]
    omega
  obtain ⟨u,rfl⟩ := card_eq_one.mp h
  specialize b _ (q (mem_singleton_self _))
  have := D.cash_one i u
  have := D.rest_one i u
  rw [card_singleton,show (Y 1 0).sum=808 by decide]
  omega

theorem at_peak {scale} (pos : 0<scale) (a : D.Peak i scale ∨ D.Beyond i scale)
    (h : (D.zeroPorts i).card=0) (e : 2^D.fee i=2*scale)
    (q : K ⊆ D.joint i) : D.Central i K := by
  have f := card_eq_zero.mp h
  rw [Central,h,e,show 0/2=0 by decide,Crown,e,show 64*(2*scale)=128*scale by omega]
  rcases a with a|a
  · rw [D.no_odd q f,and_iff_right f,and_iff_right a.1]
    exact a.test pos q
  have l := D.beyond_strict pos a f q
  exact ⟨l.le,iff_of_false l.ne' (fun g => a.2.1.ne g.2.1.symm)⟩

end Hex.Honey.World
