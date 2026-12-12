import Patterns.TwoRunKernel

/-! Matching the two first-bit recurrences without formal power series. -/

namespace Patterns.TwoRun

private theorem eval_append (u v : List ℕ) (n k : ℕ) :
    evalRow (u ++ v) n k = evalRow u n k + evalRow v n k := by
  simp [evalRow]

private theorem eval_shift (w : List ℕ) (p n k : ℕ) :
    evalRow (w.map (p + ·)) n k = if p ≤ n then evalRow w (n-p) k else 0 := by
  induction w with
  | nil => simp [evalRow]
  | cons i w ih =>
    have cons (j : ℕ) (v : List ℕ) (m : ℕ) :
        evalRow (j :: v) m k = (if j ≤ m then (m-j).choose k else 0) + evalRow v m k := rfl
    rw [List.map_cons, cons, ih]
    by_cases h : p ≤ n
    · rw [if_pos h, if_pos h, cons, show n-(p+i) = n-p-i by omega]
      split <;> split <;> first | rfl | omega
    · simp [h, show ¬ p+i ≤ n by omega]

private theorem eval_pascal (w : List ℕ) (n k : ℕ) :
    evalRow w (n+1) (k+1) = evalRow w n k + evalRow w n (k+1) := by
  induction w with
  | nil => simp [evalRow]
  | cons i w ih =>
    have cons (m s : ℕ) :
        evalRow (i :: w) m s = (if i ≤ m then (m-i).choose s else 0) + evalRow w m s := rfl
    rw [cons, cons, cons, ih]
    by_cases hi : i ≤ n
    · rw [if_pos (show i ≤ n+1 by omega), if_pos hi, if_pos hi,
        show n+1-i = n-i+1 by omega, Nat.choose_succ_succ']
      omega
    · by_cases hi' : i ≤ n+1
      · simp [hi, hi', show n+1-i = 0 by omega]
      · simp [hi, hi']

/-- Sliding the p allowed monomer shifts one step adds the first term
and removes the last. This equality also includes the empty window. -/
private theorem slide (w : List ℕ) (p n k : ℕ) :
    evalRow (monomers p w) (n+1) k + evalRow (w.map (p + ·)) n k =
      evalRow (monomers p w) n k + evalRow w n k := by
  induction p with
  | zero => simp [monomers, evalRow]
  | succ p ih =>
    have he : monomers (p+1) w = monomers p w ++ w.map (p+1 + ·) := by
      simp [monomers, List.range_succ]
    have hs : evalRow (w.map (p+1 + ·)) (n+1) k = evalRow (w.map (p + ·)) n k := by
      simp [eval_shift]
    rw [he, eval_append, eval_append, hs]
    omega

theorem row_true_zero (p k : ℕ) :
    row p k 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    have hz (w : List ℕ) : evalRow w 0 (k+1) = 0 := by
      induction w with
      | nil => rfl
      | cons i w ih => simp [evalRow] at ih ⊢
    exact hz _

theorem row_false_zero (p k : ℕ) : row p (k+1) 0 k = 0 := by
  cases k with
  | zero =>
    have hz (w : List ℕ) :
        evalRow (w.flatMap (fun i => [i+1])) 0 0 = 0 := by
      induction w with
      | nil => rfl
      | cons i w ih => simp [evalRow] at ih ⊢; exact ih
    simpa [row, tiled, monomers] using hz (List.range p)
  | succ k =>
    have hz (w : List ℕ) : evalRow w 0 (k+1) = 0 := by
      induction w with
      | nil => rfl
      | cons i w ih => simp [evalRow] at ih ⊢
    exact hz _

theorem row_true_succ (p n k : ℕ) :
    row p k (n+1) k = (if k = 0 then 0 else row p k n (k-1)) + row p k n k := by
  cases k with
  | zero => simp [row, tiled, evalRow]
  | succ k => simpa [row] using eval_pascal (tiled p (k+1)) n k

theorem row_false_succ (p n k : ℕ) :
    row p (k+1) (n+1) k + (if p ≤ n then row p k (n-p) k else 0) =
      (row p (k+1) n k + row p k n k) +
      (if p ≤ n then (if k = 0 then 0 else row p (k-1) (n-p) (k-1)) else 0) := by
  cases k with
  | zero =>
    have h := slide (tiled p 0) p n 0
    rw [eval_shift] at h
    simpa [row, tiled] using h
  | succ k =>
    have h := slide (tiled p (k+1)) p n (k+1)
    rw [eval_shift] at h
    have hd := eval_pascal ((tiled p k).map (p + ·)) n k
    rw [eval_shift _ p n k] at hd
    simp only [row, tiled, eval_append, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    omega

end Patterns.TwoRun
