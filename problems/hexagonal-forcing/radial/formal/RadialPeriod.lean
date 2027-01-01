import RadialTotals
import RadialRank

/-! For any starting order at least three, these are the exact periods and degrees of all integral linear combinations of the two geometric counts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {p q n m d c k : ℕ} {f g : ℕ → ℤ}
variable {a b : ℤ}

def pairsAt (s n : ℕ) : ℤ := P (n+s)
noncomputable def recordsAt (s n : ℕ) : ℤ := R (n+s)
noncomputable def series (a b : ℤ) (s : ℕ) := blend a b (pairsAt s) (recordsAt s)

theorem evaluate_counts (n : ℕ) :
    total grouped n=2*pairsAt 3 n ∧ total reduced n=2*recordsAt 3 n := by
  unfold pairsAt recordsAt total
  generalize e : n+3=k
  have l : 3≤k := by omega
  by_cases q : k%4=2
  · rw [if_pos q,if_pos q]
    have u := actual_totals (show 1≤k/4 by omega)
    rw [show 4*(k/4)+2=k by omega] at u
    exact ⟨u.1.symm,u.2.symm⟩
  rw [if_neg q,if_neg q,same_total l q]
  by_cases h : k%4=1
  · rw [if_pos h,odd_side l h]
    simp [Shores.Annual.side]
  rw [if_neg h,other_side l h q]
  simp

theorem series_eq (a b : ℤ) (z : 3≤k) (n : ℕ) :
    later (joint a b) (k-3) n=2*series a b k n := by
  rw [later,joint,blend,(evaluate_counts _).1,(evaluate_counts _).2]
  unfold series blend pairsAt recordsAt
  rw [show n+(k-3)+3=n+k by omega]
  ring

theorem all_steps (z : 3≤k) (v : a≠0 ∨ b≠0) (l : 0<p) :
    Stops p d (series a b k) ↔ minPeriod b∣p ∧ depth a b≤d := by
  rw [doubled_stop p d (series_eq a b z),
    linear_tail (joint_stop a b) (by decide),joint_iff v l]

theorem all_periods (z : 3≤k) (v : a≠0 ∨ b≠0) :
    Quasi p (series a b k) ↔ minPeriod b∣p := by
  rw [doubled p (series_eq a b z),later_iff p (k-3) (q:=240) (by decide) (joint_stop a b)]
  exact ⟨period_joint v,fun u => ⟨_,(top_joint v).multiple u⟩⟩

theorem periods (z : 3≤k) (p : ℕ) :
    (Quasi p (pairsAt k) ↔ 16∣p) ∧
    (Quasi p (recordsAt k) ↔ 240∣p) ∧
    (Quasi p (fun t => pairsAt k t-recordsAt k t) ↔ 240∣p) := by
  refine ⟨?_,?_,?_⟩
  · have e : series 1 0 k=pairsAt k := by
      funext n
      simp [series,blend]
    simpa only [e,minPeriod,if_pos rfl] using
      (all_periods (p:=p) (a:=1) (b:=0) z (by decide))
  · have e : series 0 1 k=recordsAt k := by
      funext n
      simp [series,blend]
    simpa [e,minPeriod] using
      (all_periods (p:=p) (a:=0) (b:=1) z (by decide))
  have e : series 1 (-1) k=(fun t => pairsAt k t-recordsAt k t) := by
    funext n
    simp [series,blend,sub_eq_add_neg]
  simpa [e,minPeriod] using
    (all_periods (p:=p) (a:=1) (b:=-1) z (by decide))

end Radial
end Hex.Honey
