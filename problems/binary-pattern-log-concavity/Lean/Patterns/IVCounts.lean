import Patterns.WeightedFamily
import Patterns.ConvDifferences

/-! A computable form of the unit-weight downward counts. The formula
and the finite-difference degree bound work for all two-run lengths. -/

namespace Patterns.Weighted.Down
open Finset Conv.Differences

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i + f i

private theorem total_eq (f : ℕ → ℕ) (p : ℕ) :
    total f p = ∑ i ∈ range p, f i := by
  induction p with
  | zero => simp [total]
  | succ p ih => rw [total,sum_range_succ,ih]

private def box (s n a : ℕ) := (n-a).descFactorial s / s.factorial

private def panel (p s n : ℕ) : ℕ → ℕ → ℕ
  | 0,a => box s n a
  | 1,a => total (fun i => box s n (a+i+1)) p
  | j+2,a => total (fun i => panel p s n (j+1) (a+i+1)) p + panel p s n j (a+p)

def coeff (p n k : ℕ) := panel p (k+1) n k 0

private theorem box_eq (s n a : ℕ) (hs : 1 ≤ s) : (box s n a:ℝ) = shifted n s a := by
  rw [box,← Nat.choose_eq_descFactorial_div_factorial,shifted]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

private theorem panel_eq (w : Family) (hb : w.base=true) (hu : w.start=true)
    (hz : w.z=1) (p s n r a : ℕ) (hs : 1 ≤ s) :
    (panel p s n r a:ℝ) = row w.model p s n r a := by
  have hd : w.model.boundary=0 := by simp [Family.model,hb,hu]
  have hx : w.model.z=1 := hz
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => rw [panel,row,box_eq _ _ _ hs]
    | 1 =>
      simp only [panel,row,total_eq,Nat.cast_sum,hd,zero_mul,add_zero,box_eq _ _ _ hs]
    | j+2 =>
      simp only [panel,row,total_eq,Nat.cast_add,Nat.cast_sum,hx,one_mul,
        ih (j+1) (by omega),ih j (by omega)]

theorem words_eq (w : Family) (hb : w.base=true) (hu : w.start=true)
    (hz : w.z=1) (n k : ℕ) (hn : 1 ≤ n) :
    w.words n k = (coeff (w.a+w.b) n k:ℝ) := by
  have h₁ : w.model.degreeShift=1 := by simp [Family.model,hb,hu]
  have h₂ : w.model.rowShift=0 := by simp [Family.model,hb,hu]
  have h₃ : w.offset=0 := by simp [Family.offset,hb,hu]
  rw [Family.words_eq_entry w n k hn,entry,h₁,h₂,h₃,Nat.add_zero,coeff,
    panel_eq w hb hu hz _ _ _ _ _ (by omega)]
  rfl

private theorem box_degree (N s a : ℕ) (h : a ≤ N) :
    Degree s (fun t => (box s (t+N) a:ℤ)) := by
  simp only [box,← Nat.choose_eq_descFactorial_div_factorial, Nat.add_sub_assoc h]
  exact (Degree.choose s).shift (N-a)

private theorem panel_degree (p s r N a : ℕ) (h : a+p*r ≤ N) :
    Degree s (fun t => (panel p s (t+N) r a:ℤ)) := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => simp only [panel]; exact box_degree _ _ _ (by omega)
    | 1 =>
      simp only [panel,total_eq,Nat.cast_sum]
      apply Degree.sum p (fun i t => (box s (t+N) (a+i+1):ℤ))
      intro i hi
      simp only [mul_one] at h
      exact box_degree _ _ _ (by omega)
    | j+2 =>
      simp only [panel,total_eq,Nat.cast_add,Nat.cast_sum]
      rw [Nat.mul_add, Nat.mul_two] at h
      apply Degree.add
      · apply Degree.sum p (fun i t => (panel p s (t+N) (j+1) (a+i+1):ℤ))
        intro i hi
        apply ih (j+1) (by omega)
        rw [Nat.mul_succ]
        omega
      · exact ih j (by omega) _ (by omega)

theorem coeff_degree (p N k : ℕ) (h : p*k ≤ N) :
    Degree (k+1) (fun t => (coeff p (t+N) k:ℤ)) :=
  panel_degree _ _ _ _ 0 (by omega)

end Patterns.Weighted.Down
