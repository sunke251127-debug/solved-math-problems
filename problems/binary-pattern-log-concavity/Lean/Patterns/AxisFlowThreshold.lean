import Patterns.AxisFlowCrest
import Patterns.AxisFlowPairKernels

/-!
# Sharp threshold for a pair of slots at every length

The adjacent minor at p factors into a positive cubic and a
linear constraint on the coefficient of the double tile.
This criterion refers to the pair, before taking products
corresponding to longer paths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {p n : ℕ} {z : ℝ}

theorem triple_count (hn : 2 ≤ n) :
    (n.choose 3:ℝ) = (n:ℝ)*(n-1)*(n-2)/6 := by
  have hh : (n.choose 3:ℝ)*3=(n.choose 2:ℝ)*((n-2:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 2
  rw [Nat.cast_sub hn,Nat.cast_choose_two] at hh
  push_cast at hh
  linarith

theorem pair_low_value (hn : 3 ≤ n) (hu : n ≤ p+3) :
    pair p z n = ((n:ℝ)-1)*(n-2)*(n-3)/6+z*domino p n := by
  rw [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pair_low _ _ hu]
  obtain _|n := n
  · omega
  rw [unit_choose,triple_count (by omega)]
  push_cast
  ring

theorem crest_identity (hp : 4 ≤ p) (z : ℝ) :
    pair p z (p+1)^2-pair p z p*pair p z (p+2) =
      ((p:ℝ)-1)*(p-2)/12*((p:ℝ)*(p-1)-2*((p:ℝ)-3)*z) := by
  rw [pair_low_value (by omega) (by omega),pair_low_value (by omega) (by omega),
    pair_low_value (by omega) (by omega),domino_at,domino_at,domino_at,
    show p+1-p-1=0 by omega,show p-p-1=0 by omega,show p+2-p-1=1 by omega]
  push_cast
  ring

theorem kernel_iff (hp : 4 ≤ p) (hz : 0 ≤ z) :
    Kernel (pair p z) ↔ 2*((p:ℝ)-3)*z ≤ (p:ℝ)*(p-1) := by
  have h : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hh : 0 < ((p:ℝ)-1)*(p-2)/12 := div_pos
    (mul_pos (by linarith) (by linarith)) (by norm_num)
  constructor
  · intro ht
    have he : pair p z p*pair p z (p+2) ≤ pair p z (p+1)^2 := by
      rw [sq]
      exact ht.cross p (p+1) 1 (by omega)
    rw [← sub_nonneg,crest_identity hp] at he
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he hh)
  intro ht
  apply monotone_kernel (pair_increases p hz)
  · simp [pair,convolve,(step_kernel p).zero,(domino_kernel p).zero]
  intro i _
  rcases lt_trichotomy i p with hi|hi|hi
  · exact before_crest hi _
  · subst i
    rw [← sub_nonneg,crest_identity hp]
    exact mul_nonneg hh.le (sub_nonneg.mpr ht)
  · exact after_crest hi hz

theorem regular_iff (hp : 4 ≤ p) (hz : 0 ≤ z) :
    RegularPairs p z ↔ 8*((p:ℝ)-3)*z ≤ (p:ℝ)*(p-1) := by
  constructor
  · intro hh
    have he := (kernel_iff hp (show 0 ≤ 4*z by positivity)).mp (hh 4 (by norm_num) le_rfl)
    linarith only [he]
  intro hh a ha hl
  apply (kernel_iff hp (mul_nonneg ha hz)).mpr
  have h : (4:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [hh,mul_le_mul_of_nonneg_right hl
    (mul_nonneg (show 0 ≤ (p:ℝ)-3 by linarith) hz)]

end Patterns.Weighted.AxisFlow
