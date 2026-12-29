import Patterns.AxisFlowBroadExclude

/-!
# Eliminating the compact alternative

A third component at a high cutoff would now have
to come from the high-weight range with a starting
width between eighteen and fifty-four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem remote_only (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ (c : Center) (z x b : ℝ), c.fits P K ∧ PulseData c z x b ∧ pulseArea c z x b < 0 ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧
      b=max (reference P K z) 0 ∧ remoteObstacle P K c z ∧
      (LongWord c → remoteLong P K c z) ∧ spaced c z x 10000000000000 3000000000000 ∧
      b+1/60 < Density.profile c.p x z := by
  obtain ⟨c,z,x,b,hc,hd,ha,hf,⟨_,_,hs⟩|he⟩ := pulse_alternatives hp hk hn
  · exact hs.impossible.elim
  exact ⟨c,z,x,b,hc,hd,ha,hf,he⟩

theorem compact_cutoff (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hl : P ≤ 17 ∨ 55 ≤ P ∨ Real.exp 129 ≤ (K:ℝ)) :
    AtMostTwo (valid P K) := by
  by_contra hn
  obtain ⟨c,z,x,b,hc,hd,_,_,_,hr,_⟩ := remote_only hp hk hn
  have hs := hr.2.1.1
  have hu := hc.1.trans hd.small
  have hv := remote_cutoff hr.2.1
  rcases hl with hl|hl|hl
  · omega
  · omega
  exact hv.not_ge hl

theorem compact_last : Real.exp 129 ≤ 2*10^56 := by
  have he : Real.exp 1 ≤ 272/100 := by linarith only [Real.exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 129
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at hh
  exact hh.trans (by norm_num)

theorem global_cutoff (hp : 1 ≤ P) (hk : 2*10^56 ≤ K) :
    AtMostTwo (valid P K) := by
  refine compact_cutoff hp (le_trans (by norm_num) hk) (.inr (.inr (compact_last.trans ?_)))
  exact_mod_cast hk

end Patterns.Weighted.AxisFlow
