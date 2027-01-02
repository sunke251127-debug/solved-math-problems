import Patterns.SpaceCompare
import Patterns.RecoveryExclusion

/-!
# A boundary estimate for the literal coefficients

At either boundary, the smaller tiling multiplicity times the
ordinary binomial is a lower bound. For the upper bound use
the larger multiplicity. Only one Pascal identity is needed.
-/

noncomputable section
namespace Patterns.Weighted.Recovery
open Axis Joint

variable {e s r i T m v P K : ℕ} {c : Center}

theorem pascal (ht : 1 ≤ T) (b : ℕ) :
    ways T b = (T+b-1).choose T + (T+b-1).choose (T-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [ways,show 1+t+b-1=t+b by omega,show 1+t-1=t by omega,
    show 1+t+b=t+b+1 by omega,show 1+t=t+1 by omega,Nat.choose_succ_succ',Nat.add_comm]

theorem bracket (he : e ≤ 1) (ht : 1 ≤ s+(r-2*i)) (b : ℕ) :
    (r-1-i).choose i*ways (s+(r-2*i)) b ≤ Space.number e s r i b ∧
    Space.number e s r i b ≤ (r-i).choose i*ways (s+(r-2*i)) b := by
  have hu := Nat.choose_le_choose i (show r-1-i ≤ r-i by omega)
  rcases (by omega : e = 0 ∨ e = 1) with h|h
  · rw [h]
    simp only [Space.number,Nat.sub_zero,zero_mul,add_zero]
    exact ⟨Nat.mul_le_mul_right _ hu,le_rfl⟩
  rw [h,pascal ht b]
  simp only [Space.number,one_mul,Nat.mul_add]
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _⟩

theorem bracket_zero (he : e ≤ 1) (ht : 1 ≤ s+r) (b : ℕ) :
    Space.number e s r 0 b = ways (s+r) b := by
  have h := bracket (e:=e) (s:=s) (r:=r) (i:=0) he (by simpa using ht) b
  simp only [mul_zero,Nat.sub_zero,Nat.choose_zero_right,one_mul] at h
  exact h.2.antisymm h.1

theorem shifts (c : Center) : rowShift c ≤ 1 ∧ degreeShift c ≤ 1 := by
  unfold rowShift degreeShift
  split_ifs <;> omega

theorem positive_strip (h : Space.Strip c m v) (hm : 1 ≤ m) (hc : c.fits P K)
    (hj : firstOddAtLeast K ≤ P) :
    Space.pressure P K c m v < Space.threshold c m v := by
  let q := c.k+rowShift c-2*m
  let N := q+m
  let T := c.k+degreeShift c+q
  have hr := h.slots
  have hd := (shifts c).1
  have hq : 3 ≤ q := by unfold q; omega
  have hn : N = q+m := rfl
  have hk : c.k ≤ N+m := by unfold N q; omega
  have ht : 2*N-1 ≤ T := by unfold N T q; omega
  have hw := Space.boundary_le c
  unfold Space.pressure Space.threshold
  apply positive_bound h.wide hc.1 (hj.trans hc.1) hq hm hn hk ht h.side h.room rfl
  · have he := (bracket (s:=c.k-1+degreeShift c) (r:=c.k-1+rowShift c) (i:=m+1)
      hw (by omega) v).2
    rw [show c.k-1+rowShift c-(m+1)=N-2 by unfold N q; omega,
      show c.k-1+degreeShift c+(c.k-1+rowShift c-2*(m+1))=T-4 by unfold T q; omega] at he
    exact he
  · have he := (bracket (s:=c.k+degreeShift c) (r:=c.k+rowShift c) (i:=m)
      hw (by omega) (c.p-4+v)).1
    rw [show c.k+rowShift c-1-m=N-1 by unfold N q; omega] at he
    exact he
  have he := (bracket (s:=c.k+1+degreeShift c) (r:=c.k+1+rowShift c) (i:=m)
    hw (by omega) (c.p-4+v-2)).2
  rw [show c.k+1+rowShift c-m=N+1 by unfold N q; omega,
    show c.k+1+degreeShift c+(c.k+1+rowShift c-2*m)=T+2 by unfold T q; omega] at he
  exact he

end Patterns.Weighted.Recovery
