import Patterns.AxisFlowHighAverage

/-!
# The cubic estimate for the actual binomial rows

Only integer offsets occur. The midpoint is the
mean of the nearest two coefficients when the
width is odd, and just one coefficient otherwise.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_midpoint (m : Model Z) (ha : a+p+3 ≤ n) (hs : 3 ≤ s)
    (hN : a+p/2+N=n) : twin m p n a s p = highMiddle p N s := by
  rw [twin,tier_zero m p n (a+p/2) s (by omega),
    tier_zero m p n (a+(p+1)/2) s (by omega),
    show n-(a+p/2)=N by omega,highMiddle]
  rcases Nat.mod_two_eq_zero_or_one p with he|he
  · rw [show n-(a+(p+1)/2)=N by omega,he,Nat.cast_zero]
    unfold highChoose
    ring
  have hh := high_pascal (N-1) (s-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N),Nat.sub_add_cancel (by omega : 1 ≤ s)] at hh
  rw [show n-(a+(p+1)/2)=N-1 by omega,he,Nat.cast_one]
  unfold highChoose at hh ⊢
  linarith only [hh]

theorem high_binomial (hN : 3 ≤ N) (hs : 3 ≤ s) (hi : 3 ≤ i) :
    highCubic (highChoose N s) (highChoose (N-1) (s-1))
      (highChoose (N-2) (s-2)) (highChoose (N-3) (s-3)) ((N:ℝ)-i) ≤
      highChoose i s := by
  have hh := high_cubic (N-3) (s-3) (i-3)
  rw [Nat.sub_add_cancel hN,Nat.sub_add_cancel hs,Nat.sub_add_cancel hi,
    show N-3+2=N-1 by omega,show s-3+2=s-1 by omega,
    show N-3+1=N-2 by omega,show s-3+1=s-2 by omega,Nat.cast_sub hN,Nat.cast_sub hi,
    show (N:ℝ)-(↑(3:ℕ):ℝ)-((i:ℝ)-(↑(3:ℕ):ℝ))=(N:ℝ)-i by ring] at hh
  exact hh

theorem high_averaged_rows (m : Model Z) (ha : a+p+3 ≤ n) (hs : 3 ≤ s)
    (hp : 18 ≤ p) (hN : a+p/2+N=n) :
    (p:ℝ)*(highMiddle p N s-highChoose (N-1) (s-1)/2+
      ((p:ℝ)^2-4)/24*highChoose (N-2) (s-2)) ≤
      ∑ i ∈ range p, tier m p n 0 (a+i+1) s := by
  apply (high_average hp (high_choose_pos (N-2) (s-2)) (high_choose_pos (N-3) (s-3))
    (highChoose N s) (highChoose (N-1) (s-1))).trans
  apply sum_le_sum
  intro i hi
  have hh := mem_range.mp hi
  have he : (i:ℝ)+1-(↑(p/2:ℕ):ℝ)=(N:ℝ)-↑(n-(a+i+1):ℕ) := by
    have hv : (i:ℝ)+1+↑(n-(a+i+1):ℕ)=(N:ℝ)+↑(p/2:ℕ) := by
      exact_mod_cast (show i+1+(n-(a+i+1))=N+p/2 by omega)
    linarith only [hv]
  rw [tier_zero m p n (a+i+1) s (by omega),he]
  exact high_binomial (N:=N) (i:=n-(a+i+1)) (by omega) hs (by omega)

end Patterns.Weighted.AxisFlow
