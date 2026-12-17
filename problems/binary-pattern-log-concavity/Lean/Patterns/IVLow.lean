import Patterns.FastMatrix

/-! Comparisons on the initial segment for unit-weight downward rows. -/

namespace Patterns.Weighted.Down
open Conv.Differences FastMatrix

private def ok (j k : ℕ) : Bool :=
  let d := 2*(j+k+2)+1
  rising d (window (fun t => cross (t+(k+1+(k+1)/2)) 0 1 j k) d)

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 4000 in
private theorem initial (j k : ℕ) (hj : j%2=1) (hu : j ≤ 17)
    (hk : j < k) (hk' : k ≤ j+2) : ok j k=true := by
  rcases (show k=j+1 ∨ k=j+2 by omega) with rfl|rfl <;>
    rcases (show j=1 ∨ j=3 ∨ j=5 ∨ j=7 ∨ j=9 ∨ j=11 ∨ j=13 ∨ j=15 ∨ j=17 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

theorem low_odd (n j k : ℕ) (hj : j%2=1) (hu : j ≤ 17) (hk : j < k)
    (hk' : k ≤ j+2) (hn : 3*k+2 ≤ 2*n) : 0 < cross n 0 1 j k := by
  let N := k+1+(k+1)/2
  have hd := cross_degree N 0 1 j k (by omega) hk (by unfold N; omega)
  have hh := hd.positive (initial j k hj hu hk hk') (n-N)
  rwa [Nat.sub_add_cancel (show N ≤ n by unfold N; omega)] at hh

/-- The upper envelope to compare with all k ≥ 20 after clearing denominators. -/
def upperNine (n : ℕ) : ℤ :=
  (21*((n:ℤ)-13))*denom n 0 1 9 - (22*((n:ℤ)-30))*numer n 0 1 9

private theorem linear (m : ℤ) : Degree 1 (fun t => ((t+31:ℕ):ℤ)-m) := by
  rw [Degree,Degree]
  intro t
  simp only [step]
  omega

private theorem upper_degree : Degree 21 (fun t => upperNine (t+31)) := by
  have h := ((linear 13).scale 21).mul (denom_degree 31 0 1 9 (by decide))
  have g := ((linear 30).scale 22).mul (numer_degree 31 0 1 9 (by decide) (by decide))
  simpa only [upperNine,sub_eq_add_neg,neg_one_mul] using h.add (g.scale (-1))

private theorem upper_init : rising 22 (window (fun t => upperNine (t+31)) 22)=true := by
  decide +kernel

theorem upper_nine (n : ℕ) (hn : 31 ≤ n) : 0 < upperNine n := by
  have h := upper_degree.positive upper_init (n-31)
  rwa [Nat.sub_add_cancel hn] at h

end Patterns.Weighted.Down
