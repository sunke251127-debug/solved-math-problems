import Patterns.LengthMoment

/-! The binomially normalized triangle is totally positive
of order two on adjacent rows and log-concave in total length. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {s i j n : ℕ}

theorem normalized_nn (hm : Kernel m) (hs : 1 ≤ s) (n : ℕ) :
    0 ≤ normalized m n s :=
  div_nonneg ((hm.factors s hs).reg.nn _) (by positivity)

theorem normalized_pos (hs : 1 ≤ s) (hn : s ≤ n) :
    0 < normalized m n s ↔ 0 < parts m s n := by
  have h : 0 < ((n-1).choose (s-1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s-1 ≤ n-1 by omega)
  exact div_pos_iff_of_pos_right h

theorem parts_scale (m : Coeffs) (hs : 1 ≤ s) (hn : s ≤ n) :
    parts m s n = ((n-1).choose (s-1):ℝ) * normalized m n s := by
  have h : 0 < ((n-1).choose (s-1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s-1 ≤ n-1 by omega)
  rw [normalized,mul_div_cancel₀ _ h.ne']

theorem reserve_scale (m : Coeffs) (hs : 1 ≤ s) (hn : s ≤ n) :
    reserve s (parts m s) n = (s:ℝ)*((n-1).choose s:ℝ) * normalized m n s := by
  have ha := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (n-1) (s-1))
  rw [Nat.sub_add_cancel hs,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega : s-1 ≤ n-1), Nat.cast_sub hs,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at ha
  rw [reserve,parts_scale m hs hn]
  linarith only [congrArg (· * normalized m n s) ha]

theorem Kernel.tp (hm : Kernel m) (hs : 1 ≤ s) (hi : s+1 ≤ i) (hij : i ≤ j) :
    normalized m j s * normalized m i (s+1) ≤
      normalized m i s * normalized m j (s+1) := by
  have hj : s+1 ≤ j := hi.trans hij
  have ha : 0 < ((i-1).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s ≤ i-1 by omega)
  have hb : 0 < ((j-1).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s ≤ j-1 by omega)
  have hz : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu := (hm.factors s hs).order i j hij
  change reserve s _ j * parts m (s+1) i ≤ reserve s _ i * parts m (s+1) j at hu
  rw [reserve_scale m hs (by omega : s ≤ i),reserve_scale m hs (by omega : s ≤ j),
    parts_scale m (by omega) hi,parts_scale m (by omega) hj,Nat.add_sub_cancel] at hu
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hz ha) hb)
  linarith only [hu]

private theorem advance_scale (m : Coeffs) (hs : 1 ≤ s) (hn : s ≤ n) :
    advance (reserve s (parts m s)) n =
      (n:ℝ)*((n-1).choose (s-1):ℝ) * normalized m (n+1) s := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (n-1) (s-1))
  rw [Nat.sub_add_cancel hs,
    Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.cast_mul,Nat.cast_mul] at he
  rw [advance,reserve_scale m hs (by omega),Nat.add_sub_cancel,he,mul_comm (s:ℝ)]

theorem Kernel.length (hm : Kernel m) (hs : 1 ≤ s) (hi : s ≤ i) (hij : i ≤ j) :
    normalized m (j+1) s * normalized m i s ≤
      normalized m (i+1) s * normalized m j s := by
  have hj := hi.trans hij
  have hp (t : ℕ) (ht : s ≤ t) : 0 < (t:ℝ)*((t-1).choose (s-1):ℝ) :=
    mul_pos (by exact_mod_cast (hs.trans ht : 1 ≤ t))
      (by exact_mod_cast Nat.choose_pos (show s-1 ≤ t-1 by omega))
  have hu := hm.marked hs i j hij
  rw [advance_scale m hs hi,advance_scale m hs hj,moment,moment,parts_scale m hs hi,
    parts_scale m hs hj] at hu
  apply le_of_mul_le_mul_left _ (mul_pos (hp i hi) (hp j hj))
  linarith only [hu]

end Patterns.Length
