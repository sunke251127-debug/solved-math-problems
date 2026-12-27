import Patterns.ManyRootsBoundary

/-!
# The first excluded part in the left constant

At exactly one width of slack, a capped part can hit its
first forbidden value only if every other part is zero.
The boundary changes the multiplicity by one.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Space

variable {p b s r n : ℕ}

theorem at_width (hp : 1 ≤ p) (hn : n=s+r+p) :
    walk p s n r 0 = pick n (s+r) - r := by
  rw [one_correction (by omega : n < 0+s+r+2*p),zero_add,shifted,if_pos (Nat.zero_le n),
    Nat.sub_zero,shifted,if_pos (by omega : p ≤ n),show n-p=s+r by omega,
    Nat.choose_self,Nat.cast_one,mul_one] <;> rfl

theorem next_width (hp : 1 ≤ p) (hn : n=s+(r+1)+p) :
    walk p s n r 1 = pick (n-1) (s+r) - r := by
  rw [one_correction (by omega : n < 1+s+r+2*p),shifted,if_pos (by omega : 1 ≤ n),
    shifted,if_pos (by omega : 1+p ≤ n),show n-(1+p)=s+r by omega,
    Nat.choose_self,Nat.cast_one,mul_one] <;> rfl

theorem correction (hp : 1 ≤ p) (hb : b ≤ 1) (hr : 1 ≤ r)
    (hn : n=s+r+p) :
    term p b s n r 0 b = pick n (s+r) - ((r-b:ℕ):ℝ) := by
  obtain _|r := r
  · omega
  rw [term,start,start]
  rcases (by omega : b=0 ∨ b=1) with h|h
  · rw [h,Nat.cast_zero,zero_mul,add_zero,Nat.sub_zero,at_width hp hn]
  have h₁ : walk p s n (r+1) 1 = pick (n-1) (s+(r+1)) := by
    rw [near (by omega : n < 1+s+(r+1)+p),shifted,if_pos (by omega : 1 ≤ n)] <;> rfl
  have h₂ := join (b:=1) (j:=s+(r+1)) (n:=n) le_rfl (by omega) (by omega)
  rw [show s+(r+1)-1=s+r by omega,Nat.cast_one,one_mul] at h₂
  rw [h,h₁,Nat.cast_one,one_mul,next_width hp hn,← h₂,Nat.add_sub_cancel]
  ring

end Patterns.Weighted.ManyRoots
