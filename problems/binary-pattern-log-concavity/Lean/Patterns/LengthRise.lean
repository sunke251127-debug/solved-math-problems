import Patterns.LengthCharacter

/-! Another comparison for a different stride. Increasing the
number of parts and total by one keeps the excess over the minimum
fixed. This time all positions in a part can be marked. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs}

/-- For i = n+1 the second factor vanishes, so the same increment argument applies. -/
private theorem rise_step (hm : Kernel m) (n : ℕ) :
    moment m (n+1) * (m ⊛ m) (n+1) ≤ moment m n * (m ⊛ m) (n+2) := by
  have hi : (moment m ⊛ m) (n+1) * m (n+1) ≤ (reserve 1 m ⊛ m) (n+2) * m n := by
    unfold convolve
    rw [sum_range_succ' _ (n+2)]
    simp only [reserve,hm.zero,mul_zero,zero_mul,add_zero,Nat.succ_sub_succ_eq_sub,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_right,sum_mul,moment]
    refine sum_le_sum fun i hi => ?_
    by_cases h : i ≤ n
    · have ht := mul_le_mul_of_nonneg_left (hm.cross i n 1 h)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (hm.nn (n+1-i)))
      linarith only [ht]
    · simp [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ i),hm.zero]
  have he := congrFun (moment_product m m) (n+1)
  have he' := congrFun (reserve_product 1 1 m m) (n+2)
  rw [comm m (moment m)] at he
  rw [comm m (reserve 1 m)] at he'
  simp only [moment,reserve,Pi.add_apply,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he he' ⊢
  linarith only [hi,congrArg (· * m (n+1)) he,congrArg (· * m n) he']

theorem Kernel.rise (hm : Kernel m) : Precedes (moment m) (advance (m ⊛ m)) := by
  intro i j hij
  unfold advance
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h0 : 0 ≤ moment m i := mul_nonneg (by positivity) (hm.nn _)
    have h1 := mul_nonneg h0 ((hm.product hm).nn (j+2))
    by_cases hp : 0 < (m ⊛ m) (i+1)
    · by_cases hq : 0 < m (j+1)
      · obtain ⟨a,b,he,ha,hb⟩ := (convolve_pos_iff hm.nn hm.nn).mp hp
        have ha' := hm.start ha
        have hb' := hm.start hb
        have hr : 0 < moment m j :=
          mul_pos (by exact_mod_cast (show 0 < j by omega))
            (hm.between hb hq (by omega) (by omega))
        have hc := pos_of_mul_pos_right ((mul_pos hr hp).trans_le ih) h0
        apply le_of_mul_le_mul_right _ hc
        linarith only [mul_le_mul_of_nonneg_right (rise_step hm j) hp.le,
          mul_le_mul_of_nonneg_right ih ((hm.product hm).nn (j+2))]
      · rwa [moment,le_antisymm (le_of_not_gt hq) (hm.nn _),mul_zero,zero_mul]
    · rwa [le_antisymm (le_of_not_gt hp) ((hm.product hm).nn (i+1)),mul_zero]

theorem Kernel.rise_power (hm : Kernel m) {s : ℕ} (hs : 1 ≤ s) :
    Precedes (moment (parts m s)) (advance (parts m (s+1))) := by
  obtain _|s := s
  · omega
  cases s with
  | zero => simpa [parts_one,parts_two] using hm.rise
  | succ s =>
    have ht := hm.rise.product (hm.factors (s+1) (by omega)).reg
    rw [← advance_product (hm.product hm).zero,assoc] at ht
    rw [(power_rules m _).1]
    intro i j hij
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht i j hij) (by positivity)

end Patterns.Length
