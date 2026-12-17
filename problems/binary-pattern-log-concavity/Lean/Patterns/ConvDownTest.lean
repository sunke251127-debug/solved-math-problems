import Patterns.ConvDownDegree
namespace Patterns.Conv.TwoDown
open Differences

theorem positive1 (n : ℕ) (hn : 2 ≤ n) : 0 < delta n 1 := by
  by_cases h : 3 ≤ n
  · obtain ⟨t,rfl⟩ : ∃ t, n=t+3 := ⟨n-3, by omega⟩
    exact (delta_degree 1 (by decide)).positive (by decide +kernel) t
  · obtain rfl : n = 2 := by omega
    decide +kernel

theorem positive3 (n : ℕ) (hn : 4 ≤ n) : 0 < delta n 3 := by
  by_cases h : 5 ≤ n
  · obtain ⟨t,rfl⟩ : ∃ t, n=t+5 := ⟨n-5, by omega⟩
    exact (delta_degree 3 (by decide)).positive (by decide +kernel) t
  · obtain rfl : n = 4 := by omega
    decide +kernel

theorem positive5 (n : ℕ) (hn : 5 ≤ n) : 0 < delta n 5 := by
  by_cases h : 7 ≤ n
  · obtain ⟨t,rfl⟩ : ∃ t, n=t+7 := ⟨n-7, by omega⟩
    exact (delta_degree 5 (by decide)).positive (by decide +kernel) t
  · have : n = 5 ∨ n = 6 := by omega
    rcases this with rfl | rfl <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check₇ :
    rising 14 (window (fun t => delta (t+9) 7) 14) = true := by
  decide +kernel

private theorem before₇ : 0 < delta 246126 7 := by decide +kernel
private theorem after₇ : delta 246127 7 < 0 := by decide +kernel

theorem transition₇ (n : ℕ) (hn : 7 ≤ n) :
    (0 < delta n 7 ↔ n < 246127) ∧ (delta n 7 < 0 ↔ 246127 ≤ n) := by
  by_cases h : 9 ≤ n
  · obtain ⟨t,rfl⟩ : ∃ t, n=t+9 := ⟨n-9, by omega⟩
    have e := (delta_degree 7 (by decide)).switch check₇ 246117 before₇ after₇ t
    change (0 < delta (t+9) 7 ↔ t ≤ 246117) ∧ (delta (t+9) 7 < 0 ↔ 246117 < t) at e
    omega
  · have : n = 7 ∨ n = 8 := by omega
    rcases this with rfl|rfl <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check₉ :
    rising 18 (window (fun t => delta (t+11) 9) 18) = true := by
  decide +kernel

private theorem before₉ : 0 < delta 178725 9 := by decide +kernel
private theorem after₉ : delta 178726 9 < 0 := by decide +kernel

theorem transition₉ (n : ℕ) (hn : 8 ≤ n) :
    (0 < delta n 9 ↔ n < 178726) ∧ (delta n 9 < 0 ↔ 178726 ≤ n) := by
  by_cases h : 11 ≤ n
  · obtain ⟨t,rfl⟩ : ∃ t, n=t+11 := ⟨n-11, by omega⟩
    have e := (delta_degree 9 (by decide)).switch check₉ 178714 before₉ after₉ t
    change (0 < delta (t+11) 9 ↔ t ≤ 178714) ∧ (delta (t+11) 9 < 0 ↔ 178714 < t) at e
    omega
  · have : n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases this with rfl|rfl|rfl <;> decide +kernel

end Patterns.Conv.TwoDown
