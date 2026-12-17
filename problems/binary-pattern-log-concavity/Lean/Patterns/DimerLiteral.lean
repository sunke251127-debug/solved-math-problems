import Patterns.DimerSharp

/-! Partial sums over shorter positive lengths and log-concavity
as a function of length for the literal binary word statistics. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset Conv Length Dimer
local infixr:67 " ⊛ " => convolve

variable (w : Family)

def history (n k : ℕ) := ∑ i ∈ range (n-1), w.words (i+1) k

def reserve (n k : ℕ) :=
  ((k:ℝ)+w.model.degreeShift+1)*w.history n k / w.words n k

theorem length_kernel (hp : 3 ≤ w.a+w.b) (m n k t : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    w.words m k*w.words (n+t) k ≤ w.words (m+t) k*w.words n k := by
  have ha : w.offset ≤ m := by unfold offset; split <;> omega
  have ht := (regular _ _ hp w.literal_boundary (legs w) (k+w.model.rowShift)
    (by rw [word_slots]; omega)).1.cross (w.span m) (w.span n) t (by unfold span; omega)
  rw [Dimer.words w m k hm,Dimer.words w (n+t) k (by omega),Dimer.words w (m+t) k (by omega),
    Dimer.words w n k (by omega),show m+t-w.offset+1=w.span m+t by unfold span; omega,
    show n+t-w.offset+1=w.span n+t by unfold span; omega]
  exact ht

private theorem initial {X : Coeffs} {s : ℕ} (hf : Free s X) (hs : 2 ≤ s)
    {t : ℕ} (ht : t ≤ 2) : (unitPart ⊛ X) t=0 := by
  have hx (n : ℕ) (h : n ≤ 1) : X n=0 := by
    refine le_antisymm (le_of_not_gt fun hh => ?_) (hf.nn _)
    have he : s ≤ n := by exact_mod_cast hf.min_length hh
    omega
  interval_cases t
  · simp [convolve,unitPart]
  · rw [unit_step,hx 0 (by omega)]
    simp [convolve,unitPart]
  · rw [unit_step,hx 1 (by omega),unit_step,hx 0 (by omega)]
    simp [convolve,unitPart]

theorem history_eq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    w.history n k=(unitPart ⊛ tiles w.model (w.a+w.b) (legs w) (k+w.model.rowShift))
      (w.span n) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [initial (tiles_free _ _ _ _) (by rw [word_slots]; omega) (by unfold span; omega)]
    simp [history]
  | succ n hn ih =>
    have ha : w.offset ≤ n := by unfold offset; split <;> omega
    rw [show w.span (n+1)=w.span n+1 by unfold span; omega,unit_step,← ih]
    rw [history,Nat.add_sub_cancel,show n=n-1+1 by omega]
    rw [sum_range_succ,show n-1+1=n by omega,history,Dimer.words _ _ _ hn]
    rfl

theorem reserve_eq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    w.reserve n k=available (legs w+(k+w.model.rowShift))
      (tiles w.model (w.a+w.b) (legs w) (k+w.model.rowShift)) (w.span n) := by
  rw [reserve,history_eq w n k hn hk,Dimer.words w n k hn,available,word_slots]
  push_cast
  rfl

theorem reserve_drop (hp : 3 ≤ w.a+w.b) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hy : 0 < w.words n (k+1)) :
    w.reserve n (k+1)+loss (w.a+w.b) w.z < w.reserve n k := by
  have hx := (LongRow.words_support w (by omega) n k hn).2.mpr
    (by have := (LongRow.words_support w (by omega) n (k+1) hn).2.mp hy; omega)
  rw [Dimer.words _ _ _ hn] at hx hy
  rw [reserve_eq w n k hn hk,reserve_eq w n (k+1) hn (by omega)]
  have he : k+1+w.model.rowShift=k+w.model.rowShift+1 := by omega
  rw [he] at hy ⊢
  exact all_insertions _ _ hp w.literal_boundary _ _ _ (by omega) hx hy

theorem reserve_lipschitz (m n k : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    (hx : 0 < w.words m k) : w.reserve n k ≤ w.reserve m k+((n:ℝ)-m) := by
  have hn : 1 ≤ n := by omega
  have ho : w.offset ≤ m := by unfold offset; split <;> omega
  rw [Dimer.words _ _ _ hm] at hx
  rw [reserve_eq _ n k hn hk,reserve_eq _ m k hm hk]
  have he : (n:ℝ)-m=(w.span n:ℝ)-w.span m := by
    unfold span
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_sub ho]
    ring
  rw [he]
  exact (tiles_free _ _ _ _).growth (by rw [word_slots]; omega) (by unfold span; omega) hx

theorem literal_slope (hp : 3 ≤ w.a+w.b) (m n k : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k) :
    (w.span n:ℝ)*w.words n k*(1/2*w.words m k+w.history m k) ≤
      (w.span m:ℝ)*w.words m k*(1/2*w.words n k+w.history n k) := by
  have hn : 1 ≤ n := by omega
  rw [history_eq _ m k hm hk,history_eq _ n k hn hk,Dimer.words _ _ _ hm,Dimer.words _ _ _ hn]
  exact (regular _ _ hp w.literal_boundary (legs w) (k+w.model.rowShift)
    (by rw [word_slots]; omega)).2 (w.span m) (w.span n) (by unfold span; omega)

end Patterns.Weighted.Family
