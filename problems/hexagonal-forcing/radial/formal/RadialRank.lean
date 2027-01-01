import RadialWitness
import RadialGap

/-! Every nonzero integral combination of the two counts has a sharp degree and an exact set of periods. The two tests at step 120 separate both fourth-order residue patterns. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {p q n m d c k : ℕ} {f g : ℕ → ℤ}
variable {a b : ℤ}

def minPeriod (b : ℤ) : ℕ := if b=0 then 16 else 240
def depth (a b : ℤ) : ℕ := if a+b=0 then 4 else 5

theorem reject_half (h : b≠0) : ¬Stops 120 5 (joint a b) := by
  intro eq
  have s := eq 3
  have t := eq 7
  rw [joint,linear_jump,diffP120x1x5,diffR120x1x5] at s
  rw [joint,linear_jump,diffP120x2x5,diffR120x2x5] at t
  omega

theorem reject_other (h : b≠0) (t : 16∣p) (f : ¬Stops p 5 (total reduced)) :
    ¬Stops p 5 (joint a b) := by
  intro s
  apply f
  intro n
  have e := s n
  rw [joint,linear_jump,totalP.multiple t n,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left h

theorem period_joint (v : a≠0 ∨ b≠0) (h : Quasi p (joint a b)) :
    minPeriod b∣p := by
  rw [minPeriod]
  split
  · next e =>
    subst b
    apply (periods_grouped _).mp
    obtain ⟨d,s⟩ := h
    refine ⟨d,fun n => ?_⟩
    have r := s n
    rw [joint,linear_jump,zero_mul,add_zero] at r
    exact (mul_eq_zero.mp r).resolve_left (by omega)
  next e =>
    have r := (joint_stop a b).common h (by decide)
    rcases divide240 _ (Nat.gcd_dvd_left 240 p) with f|f|f|f
    · have m := Nat.gcd_dvd_right 240 p
      rwa [f] at m
    · exact (reject_half e (r.multiple f)).elim
    · exact (reject_other e (by decide) fails80 (r.multiple f)).elim
    exact (reject_other e (by decide) fails48 (r.multiple f)).elim

theorem top_joint (v : a≠0 ∨ b≠0) : Stops (minPeriod b) (depth a b) (joint a b) := by
  unfold minPeriod depth
  by_cases h : b=0
  · rw [if_pos h,if_neg (by omega),h]
    intro n
    rw [joint,linear_jump,totalP n,mul_zero,zero_mul,zero_add]
  rw [if_neg h]
  split
  · next e => exact cancels e
  exact joint_stop _ _

theorem joint_depth (v : a≠0 ∨ b≠0) (l : 0<p) (s : Stops p d (joint a b)) :
    depth a b≤d := by
  have u : Quasi 240 (joint a b) := ⟨5,joint_stop a b⟩
  rw [depth]
  split
  · next e =>
    by_contra! y
    have t := (s.common u l).multiple (Nat.gcd_dvd_right p 240)
    have r := lift_stop t (show d≤3 by omega) 3
    rw [joint,linear_jump,diffP240x1x3,diffR240x1x3] at r
    omega
  next e =>
    by_contra! y
    have t := (s.common u l).multiple (Nat.gcd_dvd_right p 240)
    have r := lift_stop t (show d≤4 by omega) 3
    rw [joint,linear_jump,diffP240x1x4,diffR240x1x4] at r
    omega

theorem joint_iff (v : a≠0 ∨ b≠0) (l : 0<p) :
    Stops p d (joint a b) ↔ minPeriod b∣p ∧ depth a b≤d := by
  refine ⟨fun h => ⟨period_joint v ⟨_,h⟩,joint_depth v l h⟩,?_⟩
  exact fun h => lift_stop ((top_joint v).multiple h.1) h.2

end Radial
end Hex.Honey
