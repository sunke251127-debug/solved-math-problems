import Patterns.ChampionData

/-!
# A strict comparison using only the value at 200 and the rate

For p=5 the only undominated lines after weight 200 are
in orientation III at scores 5, 6 and 7. For p=6 and p=7
the sole such line is in orientation III at score K.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Permanent

variable {P K m k : ℕ} {u v : Bool}

set_option maxHeartbeats 800000 in
theorem comparisons :
    verify (test 5 4) = true ∧
    verify (test 5 5) = true ∧
    verify (test 6 4) = true ∧
    verify (test 6 5) = true ∧
    verify (test 7 4) = true ∧
    verify (test 7 6) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem dominates_of (hs : verify (test P K) = true) (hK : K ≤ k) (hk : k < 15)
    (hm : marked P K k u v = true) (hn : ¬(u=false ∧ v=false ∧ k=pick P K k)) :
    dominates P (pick P K k) k u v = true := by
  have hh := checked hs hk u v
  rwa [test,if_pos ⟨hK,hm,hn⟩] at hh

def value (P k : ℕ) (u v : Bool) (z : ℝ) :=
  ((a P k u:ℝ) - (b P k u v:ℝ)*z) / (d P k u:ℝ)

theorem smaller (he : dominates P m k u v = true) {z : ℝ} (hz : 200 ≤ z) :
    value P m false false z < value P k u v z := by
  rw [dominates,decide_eq_true_eq] at he
  have h₁ : (a P m false:ℝ)*d P k u + (b P k u v:ℝ)*200*(d P m false:ℝ) <
      (a P k u:ℝ)*d P m false + (b P m false false:ℝ)*200*(d P k u:ℝ) := by
    exact_mod_cast he.1
  have h₂ : (b P k u v:ℝ)*d P m false < (b P m false false:ℝ)*d P k u := by
    exact_mod_cast he.2
  have hl : 0 < (d P m false:ℝ) := by exact_mod_cast d_pos P m false
  have hr : 0 < (d P k u:ℝ) := by exact_mod_cast d_pos P k u
  rw [value,value,div_lt_div_iff₀ hl hr]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂.le (sub_nonneg.mpr hz)]

end Patterns.Weighted.Champion
