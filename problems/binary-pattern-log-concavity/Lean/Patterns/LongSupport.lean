import Patterns.LongLayers

/-! Exact positive support for all four orientations, including weight zero. -/

noncomputable section
namespace Patterns.Weighted.LongRow
open Finset

private theorem shift_support (n a s : ℕ) :
    0 ≤ shifted n s a ∧ (0 < shifted n s a ↔ a+s ≤ n) := by
  by_cases h : a ≤ n
  · rw [shifted, if_pos h]
    refine ⟨by positivity, ?_⟩
    rw [Nat.cast_pos]
    constructor
    · intro hi
      by_contra hn
      rw [Nat.choose_eq_zero_of_lt (show n-a < s by omega)] at hi
      omega
    · exact fun h => Nat.choose_pos (by omega)
  · simp [shifted,h,show ¬ a+s ≤ n by omega]

private theorem sum_support (p t n : ℕ) (hp : 0 < p) (f : ℕ → ℝ)
    (h : ∀ i, 0 ≤ f i ∧ (0 < f i ↔ t+i ≤ n)) :
    0 ≤ ∑ i ∈ range p, f i ∧ (0 < ∑ i ∈ range p, f i ↔ t ≤ n) := by
  have h0 (i : ℕ) (_ : i ∈ range p) := (h i).1
  refine ⟨sum_nonneg h0, ?_⟩
  constructor
  · intro hi
    by_contra hn
    have q (i : ℕ) (_ : i ∈ range p) : f i = 0 :=
      le_antisymm (le_of_not_gt (fun e => hn (by have := (h i).2.mp e; omega))) (h i).1
    rw [sum_eq_zero q] at hi
    exact lt_irrefl _ hi
  · intro hi
    exact sum_pos' h0 ⟨0, mem_range.mpr hp, (h 0).2.mpr (by omega)⟩

private theorem plain_aux (m : Model) (p n a s r : ℕ) (hp : 2 ≤ p) :
    0 ≤ row (bare m) p s n r a ∧
      (0 < row (bare m) p s n r a ↔ a+s+r ≤ n) := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => simpa only [row,add_zero] using shift_support n a s
    | 1 =>
      have h := sum_support p (a+s+1) n (by omega)
        (fun i => shifted n s (a+i+1)) (fun i => by
          rw [show a+s+1+i=a+i+1+s by omega]
          exact shift_support n _ _)
      simpa only [row,bare,zero_mul,add_zero] using h
    | r+2 =>
      have h := sum_support p (a+s+(r+2)) n (by omega)
        (fun i => row (bare m) p s n (r+1) (a+i+1)) (fun i => by
          rw [show a+s+(r+2)+i=a+i+1+s+(r+1) by omega]
          exact ih (r+1) (by omega) _)
      have u := ih r (by omega) (a+p)
      have h0 := mul_nonneg (bare m).hz u.1
      rw [row]
      refine ⟨add_nonneg h.1 h0, ?_⟩
      constructor
      · intro ht
        by_contra hn
        have hu := le_of_not_gt (fun e => hn (by have := u.2.mp e; omega))
        have he := le_antisymm hu u.1
        rw [he,mul_zero,add_zero] at ht
        exact hn (h.2.mp ht)
      · intro hs
        exact add_pos_of_pos_of_nonneg (h.2.mpr hs) h0

theorem plain_support (m : Model) (p n s r : ℕ) (hp : 2 ≤ p) :
    0 ≤ plain m p r n s ∧ (0 < plain m p r n s ↔ s+r ≤ n) := by
  simpa only [plain,zero_add] using plain_aux m p n 0 s r hp

theorem words_support (w : Family) (hp : 2 ≤ w.a+w.b) (n k : ℕ) (hn : 1 ≤ n) :
    0 ≤ w.words n k ∧
      (0 < w.words n k ↔ 2*k+(if w.base then 1 else 0) ≤ n) := by
  have ho : w.offset ≤ n := by unfold Family.offset; split <;> omega
  let s := k+w.model.degreeShift
  let r := k+w.model.rowShift
  let f := fun j => plain w.model (w.a+w.b) j (n-w.offset) s
  have pos (j : ℕ) : 0 ≤ f j ∧ (0 < f j ↔ s+j ≤ n-w.offset) :=
    plain_support _ _ _ _ _ hp
  rw [w.words_eq_entry n k hn,entry,row_shift,if_pos ho,row_decomp]
  change 0 ≤ f r+(if r=0 then 0 else w.model.boundary*f (r-1)) ∧
    (0 < f r+(if r=0 then 0 else w.model.boundary*f (r-1)) ↔ _)
  by_cases h : w.base = w.start
  · rw [show w.model.boundary=0 by simp [Family.model,h],zero_mul,ite_self,add_zero]
    refine ⟨(pos _).1, (pos _).2.trans ?_⟩
    cases hb : w.base <;> cases hs : w.start <;>
      simp [s,r,Family.model,Family.offset,hb,hs] at * <;> omega
  · rw [show w.model.boundary=1 by simp [Family.model,h],one_mul]
    by_cases hr : r = 0
    · rw [if_pos hr, add_zero]
      refine ⟨(pos _).1, (pos _).2.trans ?_⟩
      cases hb : w.base <;> cases hs : w.start <;>
        simp [s,r,Family.model,Family.offset,hb,hs] at *
      omega
    rw [if_neg hr]
    refine ⟨add_nonneg (pos _).1 (pos _).1, ?_⟩
    have e : s+(r-1) ≤ n-w.offset ↔ 2*k+(if w.base then 1 else 0) ≤ n := by
      cases hb : w.base <;> cases hs : w.start <;>
        simp [s,r,Family.model,Family.offset,hb,hs] at * <;> omega
    refine Iff.trans ?_ e
    constructor
    · intro ht
      by_contra hh
      have ha := le_of_not_gt (fun u => hh ((pos (r-1)).2.mp u))
      have hb := le_of_not_gt (fun u => hh (by have := (pos r).2.mp u; omega))
      exact ht.not_ge (add_nonpos hb ha)
    · intro hs
      exact add_pos_of_nonneg_of_pos (pos r).1 ((pos _).2.mpr hs)

end Patterns.Weighted.LongRow
