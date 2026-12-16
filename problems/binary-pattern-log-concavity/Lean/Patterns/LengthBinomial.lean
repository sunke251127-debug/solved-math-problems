import Patterns.LengthParts

/-! Binomial normalization, its sharpness at every positive
interior position, and the determinant bound in the number of parts. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

private theorem ratios (n s : ℕ) (hs : 1 ≤ s) (hn : s+1 ≤ n) :
    ((s:ℝ)+1)*(n-s)*((n-1).choose (s-1):ℝ)*((n-1).choose (s+1):ℝ) =
      (s:ℝ)*(n-s-1)*((n-1).choose s:ℝ)^2 := by
  have ha := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (n-1) (s-1))
  have hb := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (n-1) s)
  rw [Nat.sub_add_cancel hs,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega : s-1 ≤ n-1), Nat.cast_sub hs,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at ha
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (by omega : s ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hb
  linarith only [congrArg (· * (s+1:ℝ) * ((n-1).choose (s+1):ℝ)) ha,
    congrArg (· * (s:ℝ) * ((n-1).choose s:ℝ)) hb]

theorem unit_formula {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    parts unitPart s n = ((n-1).choose (s-1) : ℝ) := by
  simpa only [Nat.sub_add_cancel hs,Nat.sub_add_cancel hn] using unit_choose (s-1) (n-1)

theorem unit_sharp {s n : ℕ} (hs : 1 ≤ s) (hn : s < n) :
    ((s:ℝ)+1)*(1-parts unitPart s n*parts unitPart (s+2) n/parts unitPart (s+1) n^2)
      = (n:ℝ)/(n-s) := by
  have hd : 0 < (n:ℝ)-s := sub_pos.mpr (by exact_mod_cast hn)
  have hp : 0 < ((n-1).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s ≤ n-1 by omega)
  rw [unit_formula hs (by omega),unit_formula (s := s+2) (by omega) (by omega),
    unit_formula (s := s+1) (by omega) (by omega),Nat.add_sub_cancel,show s+2-1=s+1 by omega]
  field_simp
  linarith only [ratios n s hs hn]

def normalized (m : Coeffs) (n s : ℕ) :=
  parts m s n / ((n-1).choose (s-1):ℝ)

theorem Kernel.ultra {m : Coeffs} (hm : Kernel m) {s n : ℕ}
    (hs : 1 ≤ s) (hn : s+2 ≤ n) :
    normalized m n s * normalized m n (s+2) ≤ normalized m n (s+1)^2 := by
  have ha : 0 < ((n-1).choose (s-1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s-1 ≤ n-1 by omega)
  have hb : 0 < ((n-1).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s ≤ n-1 by omega)
  have hc : 0 < ((n-1).choose (s+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s+1 ≤ n-1 by omega)
  have hd : 0 < (n:ℝ)-s := sub_pos.mpr (by exact_mod_cast (show s < n by omega))
  unfold normalized
  rw [Nat.add_sub_cancel,show s+2-1=s+1 by omega]
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < ((s:ℝ)+1)*(n-s) by positivity)
  have hh := (hm.factors s hs).cross_bound hm n
  change ((s:ℝ)+1)*(n-s)*parts m s n*parts m (s+2) n ≤
    (s:ℝ)*(n-s-1)*parts m (s+1) n^2 at hh
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ((n-1).choose s:ℝ)),
    congrArg (· * (parts m (s+1) n)^2) (ratios n s hs (by omega))]

end Patterns.Length
