import JointReduce
import JointSixteen

/-! Sharp onset and least period for the numerical counts, even after forgetting the identities of all labels. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

theorem joint_sixteen (h : 1≤k) : (pairsAt k).card=16 ↔ k%48=18 := by
  rw [joint_card h,sample_tally k,table_sixteen _ (sample_bounds h),(sample_mod k).1]

theorem card_periods {d p : ℕ} (x : 1≤d) (h : 0<p) :
    (∀ k, d≤k → (pairsAt (k+p)).card=(pairsAt k).card) ↔ 15≤d ∧ 48 ∣ p := by
  constructor
  · intro w
    have t := (joint_sixteen (show 1≤48*d+18+p by omega)).mp
      ((w (48*d+18) (by omega)).trans
        ((joint_sixteen (by omega : 1≤48*d+18)).mpr (by omega)))
    have u : 48 ∣ p := by omega
    refine ⟨?_,u⟩
    by_contra! n
    have f := w 14 (by omega)
    rw [joint_card (by omega : 1≤14+p),joint_card (by decide : 1≤14),sample_tally (14+p)] at f
    have v : sample (14+p)=62 := by unfold sample;split <;> omega
    rw [v,table_fourteen.1,table_fourteen.2] at f
    contradiction
  intro w k l
  rw [(joint_periods x h).mpr w k l]

end Ternary

end Hex.Honey
