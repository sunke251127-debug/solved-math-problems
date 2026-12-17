import Patterns.IVCounts
import Patterns.SignWindow

/-! The sign of the difference of adjacent scaled gaps, after clearing
the two denominators, is polynomial throughout the indicated tail. -/

namespace Patterns.Weighted.Down
open Conv.Differences

def delta (p n k : ℕ) : ℤ :=
  ((k:ℤ)+1)*(coeff p n (k-1)*(coeff p n (k+1):ℤ)^3) +
    (coeff p n k:ℤ)^2*(coeff p n (k+1):ℤ)^2 +
    (-((k:ℤ)+2))*((coeff p n k:ℤ)^3*coeff p n (k+2))

theorem delta_degree (p N k : ℕ) (hk : 1 ≤ k) (h : p*(k+2) ≤ N) :
    Degree (4*k+6) (fun t => delta p (t+N) k) := by
  have h₁ := coeff_degree p N (k-1)
    ((Nat.mul_le_mul_left p (by omega : k-1 ≤ k+2)).trans h)
  have h₂ := coeff_degree p N k
    ((Nat.mul_le_mul_left p (by omega : k ≤ k+2)).trans h)
  have h₃ := coeff_degree p N (k+1)
    ((Nat.mul_le_mul_left p (by omega : k+1 ≤ k+2)).trans h)
  have h₄ := coeff_degree p N (k+2) h
  have l := h₁.mul ((h₃.mul h₃).mul h₃)
  have m := (h₂.mul h₂).mul (h₃.mul h₃)
  have r := ((h₂.mul h₂).mul h₂).mul h₄
  rw [show k-1+1+(k+1+1+(k+1+1)+(k+1+1))=4*k+6 by omega] at l
  rw [show k+1+(k+1)+(k+1+1+(k+1+1))=4*k+6 by omega] at m
  rw [show k+1+(k+1)+(k+1)+(k+2+1)=4*k+6 by omega] at r
  simpa only [delta,pow_succ,pow_zero,one_mul] using
    ((l.scale ((k:ℤ)+1)).add m).add (r.scale (-((k:ℤ)+2)))

theorem gap_sign (w : Family) (hb : w.base=true) (hu : w.start=true)
    (hz : w.z=1) (n k : ℕ) (hn : 1 ≤ n)
    (h₁ : 0 < w.words n k) (h₂ : 0 < w.words n (k+1)) :
    (w.gap false n k < w.gap false n (k+1) ↔ 0 < delta (w.a+w.b) n k) ∧
    (w.gap false n (k+1) < w.gap false n k ↔ delta (w.a+w.b) n k < 0) := by
  have h : (w.gap false n (k+1)-w.gap false n k) *
      (w.words n k^2*w.words n (k+1)^2) = (delta (w.a+w.b) n k:ℝ) := by
    simp only [Family.gap,Bool.false_eq_true,if_false,Nat.add_sub_cancel,delta]
    push_cast
    simp only [← words_eq w hb hu hz n _ hn]
    field_simp
    ring
  have ht := mul_pos (sq_pos_of_pos h₁) (sq_pos_of_pos h₂)
  have hp := mul_pos_iff_of_pos_right ht
    (a:=w.gap false n (k+1)-w.gap false n k)
  have hm := mul_lt_mul_iff_left₀ ht
    (b:=w.gap false n (k+1)-w.gap false n k) (c:=0)
  rw [h,sub_pos,Int.cast_pos] at hp
  rw [h,zero_mul,sub_neg,Int.cast_lt_zero] at hm
  exact ⟨hp.symm,hm.symm⟩

end Patterns.Weighted.Down
