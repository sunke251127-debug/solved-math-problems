import Patterns.IVDifference

/-! All five unit-weight transitions. The signs on the whole half-lines
are deduced from the initial differences and two evaluations. -/

namespace Patterns.Weighted.Down
open Conv.Differences

set_option maxHeartbeats 2200000 in
private theorem init_three_at_2 :
    oneTurn 15 (window (fun t => delta 1 (t+6) 2) 15)=true := by
  decide +kernel

private theorem before_three_at_2 : 0 < delta 1 8 2 := by decide +kernel
private theorem after_three_at_2 : delta 1 9 2 < 0 := by decide +kernel

theorem three_at_2 (n : ℕ) (hn : 6 ≤ n) :
    (0 < delta 1 n 2 ↔ n < 9) ∧ (delta 1 n 2 < 0 ↔ 9 ≤ n) := by
  obtain ⟨t,rfl⟩ : ∃ t,n=t+6 := ⟨n-6,by omega⟩
  have e := (delta_degree 1 6 2 (by decide) (by decide)).sign_switch
    init_three_at_2 2 before_three_at_2 after_three_at_2 t
  change (0 < delta 1 (t+6) 2 ↔ t ≤ 2) ∧ (delta 1 (t+6) 2 < 0 ↔ 2 < t) at e
  omega

set_option maxHeartbeats 2200000 in
private theorem init_three_at_4 :
    oneTurn 23 (window (fun t => delta 1 (t+9) 4) 23)=true := by
  decide +kernel

private theorem before_three_at_4 : 0 < delta 1 17 4 := by decide +kernel
private theorem after_three_at_4 : delta 1 18 4 < 0 := by decide +kernel

theorem three_at_4 (n : ℕ) (hn : 9 ≤ n) :
    (0 < delta 1 n 4 ↔ n < 18) ∧ (delta 1 n 4 < 0 ↔ 18 ≤ n) := by
  obtain ⟨t,rfl⟩ : ∃ t,n=t+9 := ⟨n-9,by omega⟩
  have e := (delta_degree 1 9 4 (by decide) (by decide)).sign_switch
    init_three_at_4 8 before_three_at_4 after_three_at_4 t
  change (0 < delta 1 (t+9) 4 ↔ t ≤ 8) ∧ (delta 1 (t+9) 4 < 0 ↔ 8 < t) at e
  omega

set_option maxHeartbeats 2200000 in
private theorem init_three_at_6 :
    oneTurn 31 (window (fun t => delta 1 (t+12) 6) 31)=true := by
  decide +kernel

private theorem before_three_at_6 : 0 < delta 1 61 6 := by decide +kernel
private theorem after_three_at_6 : delta 1 62 6 < 0 := by decide +kernel

theorem three_at_6 (n : ℕ) (hn : 12 ≤ n) :
    (0 < delta 1 n 6 ↔ n < 62) ∧ (delta 1 n 6 < 0 ↔ 62 ≤ n) := by
  obtain ⟨t,rfl⟩ : ∃ t,n=t+12 := ⟨n-12,by omega⟩
  have e := (delta_degree 1 12 6 (by decide) (by decide)).sign_switch
    init_three_at_6 49 before_three_at_6 after_three_at_6 t
  change (0 < delta 1 (t+12) 6 ↔ t ≤ 49) ∧ (delta 1 (t+12) 6 < 0 ↔ 49 < t) at e
  omega

set_option maxHeartbeats 2200000 in
private theorem init_three_at_8 :
    oneTurn 39 (window (fun t => delta 1 (t+15) 8) 39)=true := by
  decide +kernel

private theorem before_three_at_8 : 0 < delta 1 2307 8 := by decide +kernel
private theorem after_three_at_8 : delta 1 2308 8 < 0 := by decide +kernel

theorem three_at_8 (n : ℕ) (hn : 15 ≤ n) :
    (0 < delta 1 n 8 ↔ n < 2308) ∧ (delta 1 n 8 < 0 ↔ 2308 ≤ n) := by
  obtain ⟨t,rfl⟩ : ∃ t,n=t+15 := ⟨n-15,by omega⟩
  have e := (delta_degree 1 15 8 (by decide) (by decide)).sign_switch
    init_three_at_8 2292 before_three_at_8 after_three_at_8 t
  change (0 < delta 1 (t+15) 8 ↔ t ≤ 2292) ∧ (delta 1 (t+15) 8 < 0 ↔ 2292 < t) at e
  omega

set_option maxHeartbeats 2200000 in
private theorem init_four_at_2 :
    oneTurn 15 (window (fun t => delta 2 (t+8) 2) 15)=true := by
  decide +kernel

private theorem before_four_at_2 : 0 < delta 2 67 2 := by decide +kernel
private theorem after_four_at_2 : delta 2 68 2 < 0 := by decide +kernel

theorem four_at_2 (n : ℕ) (hn : 7 ≤ n) :
    (0 < delta 2 n 2 ↔ n < 68) ∧ (delta 2 n 2 < 0 ↔ 68 ≤ n) := by
  rcases (show n=7 ∨ 8 ≤ n by omega) with rfl|h
  · decide +kernel
  obtain ⟨t,rfl⟩ : ∃ t,n=t+8 := ⟨n-8,by omega⟩
  have e := (delta_degree 2 8 2 (by decide) (by decide)).sign_switch
    init_four_at_2 59 before_four_at_2 after_four_at_2 t
  change (0 < delta 2 (t+8) 2 ↔ t ≤ 59) ∧ (delta 2 (t+8) 2 < 0 ↔ 59 < t) at e
  omega

end Patterns.Weighted.Down
