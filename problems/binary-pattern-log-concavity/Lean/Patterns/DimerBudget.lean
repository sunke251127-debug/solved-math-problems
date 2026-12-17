import Patterns.DimerTile

/-! Replace one dimer by two monomers. Matching the total length
preserves a uniform coefficientwise factor 6p−14, sharp at p = 3 and 4. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable (p : ℕ)

private theorem two (p : ℕ) (hp : 1 ≤ p) :
    (p.choose 2:ℝ)*2=p*((p:ℝ)-1) := by
  have ht := Nat.choose_succ_right_eq p 1
  rw [Nat.choose_one_right] at ht
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hp]
  exact_mod_cast ht

private theorem three (p : ℕ) (hp : 1 ≤ p) :
    ((p+1).choose 3:ℝ)*6=((p:ℝ)+1)*p*(p-1:ℝ) := by
  have ht : ((p+1).choose 3:ℝ)*3=((p:ℝ)+1)*(p.choose 2:ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq p 2).symm
  linarith only [ht,congrArg (fun x => ((p:ℝ)+1)*x) (two p hp)]

private theorem first (hp : 3 ≤ p) :
    6*(p:ℝ)-14 ≤ (step p ⊛ step p) (p+2) := by
  rw [pair_low _ _ (by omega),unit_choose]
  have ht := three p (by omega)
  rcases hp.eq_or_lt with hh|hh
  · subst p; norm_num
  have h : (4:ℝ) ≤ p := by exact_mod_cast hh
  linarith only [ht,mul_nonneg (mul_nonneg (show 0 ≤ (p:ℝ)-3 by linarith only [h])
    (sub_nonneg.mpr h)) (show 0 ≤ (p:ℝ)+7 by positivity)]

private theorem second (hp : 3 ≤ p) :
    2*(6*(p:ℝ)-14) ≤ (step p ⊛ step p) (p+3) := by
  rw [pair_low _ _ le_rfl,unit_choose]
  have ht := three (p+1) (by omega)
  push_cast at ht
  rcases hp.eq_or_lt with hh|hh
  · subst p; norm_num [Nat.choose]
  have h : (4:ℝ) ≤ p := by exact_mod_cast hh
  have hm : 0 ≤ (p:ℝ)^2+7*p-42 := by nlinarith
  linarith only [ht,mul_nonneg (sub_nonneg.mpr h) hm]

private theorem gradient (hp : 3 ≤ p) : 6*(p:ℝ)-14 ≤ partialPair p (p+3) := by
  have ht := pair_step p (p+2)
  rw [pair_low _ _ le_rfl,pair_low _ _ (by omega),
    unit_choose,unit_choose,Nat.choose_succ_succ,Nat.cast_add] at ht
  rw [partialPair,unit_step,capped_pair_at p (by omega),Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  have h2 := two (p+1) (by omega)
  push_cast at h2
  unfold partialPair at ht
  linarith only [ht,h2,sq_nonneg ((p:ℝ)-9/2)]

theorem replacement (hp : 3 ≤ p) (n : ℕ) :
    (6*(p:ℝ)-14)*domino p n ≤ (step p ⊛ step p) n := by
  rw [domino_at]
  rcases lt_or_ge n (p+2) with h|h
  · rw [show n-p-1=0 by omega,Nat.cast_zero,mul_zero]
    exact convolve_nn (step_kernel p).nn (step_kernel p).nn _
  rcases h.eq_or_lt with h|hh'
  · subst n
    simpa [show p+2-p-1=1 by omega] using first p hp
  have hh : p+3 ≤ n := hh'
  clear h hh'
  induction n,hh using Nat.le_induction with
  | base =>
    rw [show p+2+1-p-1=2 by omega,Nat.cast_ofNat,mul_comm]
    exact second p hp
  | succ n h ih =>
    rw [pair_step,show n+1-p-1=n-p-1+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith only [ih,(gradient p hp).trans (partial_mono p h)]

end Patterns.Weighted.Dimer
