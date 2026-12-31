import JointSeason
import JointTableCheck

/-! Reduce every order to the initial prefix or its first full period. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

def sample (k : ℕ) := if k≤62 then k else 15+(k-15)%48

theorem sample_bounds (h : 1≤k) : sample k ∈ Icc 1 62 := by
  unfold sample
  rw [mem_Icc]
  split <;> omega

theorem sample_large (h : 62<k) : 15≤sample k ∧ sample k<k ∧ 48∣(k-sample k) := by
  rw [sample,if_neg (not_le.mpr h)]
  omega

theorem sample_mod (k : ℕ) : sample k%48=k%48 ∧ sample k≤k := by
  unfold sample
  split <;> omega

theorem sample_eq (k : ℕ) : pairsAt k=pairsAt (sample k) := by
  by_cases w : k≤62
  · rw [sample,if_pos w]
  obtain ⟨a,b,c⟩ := sample_large (not_le.mp w)
  have t := (joint_periods (d:=15) (by decide) (Nat.sub_pos_of_lt b)).mpr
    ⟨le_rfl,c⟩ (sample k) a
  rwa [Nat.add_sub_of_le b.le] at t

theorem sample_tally (k : ℕ) : tally k=tally (sample k) := by
  by_cases w : k≤62
  · rw [sample,if_pos w]
  obtain ⟨a,b,c⟩ := sample_large (not_le.mp w)
  have t := (menu_periods 15 _ (Nat.sub_pos_of_lt b)).mpr
    ⟨by decide,c⟩ (sample k) a
  rw [Nat.add_sub_of_le b.le] at t
  have y : k%8=sample k%8 := by omega
  have z : k%4=sample k%4 := by omega
  simp [tally,t,modeCount,z,y,show 14≤k by omega,show 14≤sample k by omega,
    show 10≤k by omega,show 10≤sample k by omega,show 9≤k by omega,show 9≤sample k by omega,
    show k≠9 by omega,show sample k≠9 by omega,show k≠10 by omega,show sample k≠10 by omega,
    show k≠14 by omega,show sample k≠14 by omega]

theorem joint_card (h : 1≤k) : (pairsAt k).card=tally k := by
  rw [sample_eq k, sample_tally k, table_check _ (sample_bounds h)]

theorem joint_max (h : 1≤k) : (pairsAt k).card≤17 ∧
    ((pairsAt k).card=17 ↔ k%24=6 ∧ 30≤k) := by
  rw [joint_card h,sample_tally k]
  obtain ⟨v,u⟩ := table_peaks _ (sample_bounds h)
  refine ⟨v,u.trans ?_⟩
  unfold sample
  split <;> omega

end Ternary

end Hex.Honey
