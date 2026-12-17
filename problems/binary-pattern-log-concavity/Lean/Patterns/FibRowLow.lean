import Patterns.FastMatrix

/-! Kernel-checked initial differences on the original diagonal. -/

namespace Patterns.FibRow
open Conv.Differences FastMatrix

private def start (k : ℕ) := max (k+3) ((3*k+3)/2)

private def ok (j k : ℕ) :=
  let d := 2*(j+k)+1
  rising d (window (fun t => cross (t+start k) 2 0 j k) d)

set_option maxHeartbeats 3200000 in
private theorem short (j k : ℕ) (hj : j%2=1) (hu : j < 11)
    (hk : j < k) (hk' : k ≤ j+2) : ok j k=true := by
  rcases (show k=j+1 ∨ k=j+2 by omega) with rfl|rfl <;>
    rcases (show j=1 ∨ j=3 ∨ j=5 ∨ j=7 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 4000 in
private theorem medium (k : ℕ) (hk : 11 < k) (hk' : k < 32) : ok 11 k=true := by
  rcases (show k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨ k=28 ∨ k=29 ∨ k=30 ∨ k=31 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem step (n j k : ℕ) (hj : j%2=1) (hu : j ≤ 11)
    (hk : j < k) (hk' : k ≤ j+2 ∨ j=11 ∧ k < 32)
    (hn : 1 ≤ n) (hv : k ≤ (2*n-2)/3) : 0 < cross n 2 0 j k := by
  have h : ok j k=true := by
    rcases hu.eq_or_lt with rfl|hl
    · exact medium k hk (by omega)
    exact short j k hj hl hk (by omega)
  by_cases hh : n < start k
  · unfold start at hh
    obtain ⟨rfl,rfl,rfl⟩ : n=4 ∧ j=1 ∧ k=2 := by omega
    decide +kernel
  have hd := cross_degree (start k) 2 0 j k (by omega) hk (by unfold start; omega)
  have hc := hd.positive h (n-start k)
  rwa [Nat.sub_add_cancel (by omega : start k ≤ n)] at hc

end Patterns.FibRow
