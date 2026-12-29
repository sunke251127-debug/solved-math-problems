import Patterns.AxisFlowUlcWeights

/-!
# The normalized binomial factors absorb the two costs

Subtract the two sides after clearing positive denominators.
Expanding in the nonnegative offsets from q = 2, m = q+1 and s = q+1
gives nonnegative coefficients. The endpoint with no right marker
uses the stronger lower bound s ≥ 7.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitCost (q m : ℕ) (x : ℝ) : Prop :=
  (q:ℝ)*(q-1:ℝ)*((m:ℝ)+1)^2*x ≤ ((q:ℝ)+2)*(q+1)*(m:ℝ)^2

theorem marked_cost (hq : 2 ≤ q) (hm : q+1 ≤ n) (hs : q+1 ≤ s) :
    hitCost q n ((1+markExtra q n/3)*shiftCost s) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he : (2:ℝ) < s := by exact_mod_cast (show 2 < s by omega)
  have hd : (0:ℝ) < s-2 := by linarith
  unfold hitCost markExtra shiftCost
  field_simp
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hq
  rw [ha,hb,hc,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem plain_cost (hq : 2 ≤ q) (hm : q+1 ≤ n) (hs : q+1 ≤ s) (hs' : 7 ≤ s) :
    hitCost q n (shiftCost s) := by
  have hh := marked_cost hq hm hs
  have hr : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hz := (mark_extra hq hm).1
  unfold hitCost at hh ⊢
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (by have := sub_nonneg.mpr hr; positivity)
  linarith only [mul_nonneg hz (shift_nonneg hs')]

theorem last_cost (hn : 3 ≤ n) (hs : 7 ≤ s) :
    hitCost 2 n (3/2*lastExtra n*shiftCost s) := by
  have he : (2:ℝ) < s := by exact_mod_cast (show 2 < s by omega)
  have hd : (0:ℝ) < s-2 := by linarith
  unfold hitCost lastExtra shiftCost
  push_cast
  field_simp
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hs
  rw [ha,hb,← sub_nonneg]
  push_cast
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
