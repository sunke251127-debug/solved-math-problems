import Patterns.NestedStep
import Patterns.NestedLimit

/-! Exact witnesses at q=2 and q=3. A structurally recursive natural
number evaluation is proved equal to the real word counts before use. -/

namespace Patterns.Nested
open Chain

private def ab (u : Bool) (l : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | _+1, 0, k =>
    (if u = true ∧ k = 0 then 1 else 0, if u = false ∧ k = 0 then 1 else 0)
  | t+1, n+1, k =>
    let prev := ab u l t n
    let jumps := ∑ i ∈ Finset.range l,
      if i = n ∧ i = k ∧ u = false then 1
      else if i < n ∧ i < k then (ab u l t (n-(i+1)) (k-(i+1))).1 else 0
    let last := if l ≤ n ∧ l ≤ k then (ab u l t (n-l) (k-l)).2 else 0
    ((prev k).1 + jumps + last,
      if k = 0 then (if u then 0 else 1) else (prev (k-1)).1 + (prev k).2)

private theorem ab_eq (u : Bool) (l t n k : ℕ) (h : n < t) :
    staircase.A u l 1 n k = ((ab u l t n k).1 : ℝ) ∧
    staircase.B u l 1 n k = ((ab u l t n k).2 : ℝ) := by
  induction t generalizing n k with
  | zero => omega
  | succ t ih =>
    cases n with
    | zero =>
      rw [ab, A_init, B_init]
      split_ifs <;> simp
    | succ n =>
      simp only [ab, Nat.cast_add, Nat.cast_sum]
      constructor
      · rw [staircase_step, (ih n k (by omega)).1]
        congr 1
        · congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [jump]
          split_ifs <;> simp [(ih (n-(i+1)) (k-(i+1)) (by omega)).1]
        · rw [tailB]
          split_ifs <;> simp [(ih (n-l) (k-l) (by omega)).2]
      · cases k with
        | zero => cases u <;> simp [B_zero]
        | succ k => simp [B_succ, (ih n k (by omega)).1, (ih n (k+1) (by omega)).2]

/-- Evaluate the unit-weight chain with l extras on words of length n. -/
def entries (base u : Bool) (l : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k =>
    let r := ab u l (n+1) n
    if base = !u then (r k).1 + (r k).2
    else if u then (r k).1 + (r (k+1)).2
    else (if k = 0 then 0 else (r (k-1)).1) + (r k).2

theorem entries_eq (p : Chain) (base u : Bool) (l : ℕ)
    (hw : ∀ i < l, p.width i = i+1) (n k : ℕ) :
    p.count base u l 1 n k = (entries base u l n k : ℝ) := by
  rw [p.count_congr staircase base u l (fun i hi => hw i hi)]
  cases n with
  | zero => simp [count, joint, entries]
  | succ n =>
    have ha (j : ℕ) := (ab_eq u l (n+1) n j (by omega)).1
    have hb (j : ℕ) := (ab_eq u l (n+1) n j (by omega)).2
    by_cases he : base = !u
    · subst base
      simp [entries, count_opposite, ha, hb]
    · cases u <;> cases base <;> cases k <;> simp_all [entries, count_down, count_up]

structure Site where
  n : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

/-- The unit-weight witnesses with one or two extra patterns.
The last four sites also give the values at the proposed minimizers. -/
def sample : Bool → Bool → Bool → Site
  | false, true,  false => ⟨26, 1, 2, 71, 1266⟩
  | false, false, true  => ⟨25, 2, 47, 737, 7721⟩
  | false, false, false => ⟨5, 1, 1, 4, 9⟩
  | false, true,  true  => ⟨5, 1, 5, 6, 5⟩
  | true,  true,  false => ⟨29, 2, 54, 727, 6701⟩
  | true,  false, true  => ⟨14, 2, 25, 132, 485⟩
  | true,  false, false => ⟨12, 2, 11, 55, 201⟩
  | true,  true,  true  => ⟨14, 2, 78, 286, 880⟩

set_option maxHeartbeats 3000000 in
private theorem samples (triple base u : Bool) :
    let l := if triple then 2 else 1
    let t := sample triple base u
    entries base u l t.n (t.k-1) = t.a ∧ entries base u l t.n t.k = t.b ∧
      entries base u l t.n (t.k+1) = t.c := by
  cases triple <;> cases base <;> cases u <;> decide +kernel

theorem Chain.sample_counts (p : Chain) (triple base u : Bool)
    (hw : ∀ i < (if triple then 2 else 1), p.width i = i+1) :
    let l := if triple then 2 else 1
    let t := sample triple base u
    p.count base u l 1 t.n (t.k-1) = t.a ∧ p.count base u l 1 t.n t.k = t.b ∧
      p.count base u l 1 t.n (t.k+1) = t.c := by
  dsimp only
  rw [entries_eq p base u _ hw, entries_eq p base u _ hw, entries_eq p base u _ hw]
  exact_mod_cast samples triple base u

theorem Chain.small_failure (p : Chain) (base u : Bool) (l : ℕ) (hl : l=1 ∨ l=2)
    (hw : ∀ i < l, p.width i = i+1) :
    ∃ n k, 1 ≤ n ∧ 1 ≤ k ∧ 0 < p.count base u l 1 n k ∧
      p.gap base u l 1 true n k < 1 := by
  obtain ⟨v, rfl⟩ : ∃ v : Bool, l = if v then 2 else 1 := by
    rcases hl with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have ⟨ha, hb, hc⟩ := p.sample_counts v base u hw
  refine ⟨(sample v base u).n, (sample v base u).k, ?_⟩
  rw [gap, ha, hb, hc]
  cases v <;> cases base <;> cases u <;> norm_num [sample, shift]

/-- This certifies attainment, independently of the lower bound. -/
theorem Chain.triple_value (p : Chain) (base u : Bool)
    (hw : ∀ i < 2, p.width i = i+1) :
    p.gap base u 2 1 false (sample true base u).n 2 =
      if base then (if u then 69/143 else 500025/528529)
      else (if u then 5299/5808 else 222/275) := by
  have ⟨ha, hb, hc⟩ := p.sample_counts true base u hw
  have hk : (sample true base u).k = 2 := by cases base <;> cases u <;> rfl
  simp only [if_true, hk] at ha hb hc
  rw [gap, ha, hb, hc]
  cases base <;> cases u <;> norm_num [sample]

end Patterns.Nested
