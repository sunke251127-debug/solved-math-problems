import Patterns.AxisFlowUlcWeights

/-!
# The normalized binomial factors absorb the two costs

Subtract the two sides after clearing positive denominators.
Expanding in the nonnegative offsets from q = 3, m = q+1 and s = q+1
gives nonnegative coefficients. For q = 2 it suffices to use the
uniform shift bound of two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitCost (q m : ℕ) (x : ℝ) : Prop :=
  (q:ℝ)*(q-1:ℝ)*((m:ℝ)+1)^2*x ≤ ((q:ℝ)+2)*(q+1)*(m:ℝ)^2

theorem hitCost.down (hc : hitCost q n x) (hq : 2 ≤ q) (hy : y ≤ x) :
    hitCost q n y := by
  have hh : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ q by omega))
  exact le_trans (mul_le_mul_of_nonneg_left hy
    (show 0 ≤ (q:ℝ)*(q-1:ℝ)*((n:ℝ)+1)^2 by positivity)) hc

theorem cost_two (hn : 3 ≤ n) : hitCost 2 n 3 := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hn
  rw [hitCost,ha,← sub_nonneg]
  push_cast
  ring_nf
  positivity

set_option maxHeartbeats 900000 in
theorem marked_cost (hq : 2 ≤ q) (hm : q+1 ≤ n) (hs : q+1 ≤ s) :
    hitCost q n ((1+markExtra q n/3)*shiftCost s) := by
  by_cases h : q = 2
  · subst q
    have hy := (mark_extra (q:=2) le_rfl hm).1
    have hz : markExtra 2 n ≤ 1 := by
      unfold markExtra
      push_cast
      rw [div_le_one (by positivity)]
      linarith
    apply (cost_two hm).down le_rfl
    linarith only [hz,mul_le_mul_of_nonneg_left (shift_upper (s:=s) (by omega))
      (show 0 ≤ 1+markExtra 2 n/3 by positivity)]
  have hq' : 3 ≤ q := by omega
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he : (2:ℝ) < s := by exact_mod_cast (show 2 < s by omega)
  have hd : (0:ℝ) < s-2 := by linarith
  have hw : 0 < 149*(s:ℝ)-224 := by linarith
  rw [shiftCost,if_neg (by omega : s ≠ 3)]
  have join (x y z : ℝ) (hy : 0 < y) (hz : 0 < z) :
      1+x/y/z = (y*z+x)/(y*z) := by
    field_simp <;> ring
  unfold hitCost markExtra sharpCost hitSlope
  rw [join _ ((q:ℝ)*(n+1)) 3 (by positivity) (by norm_num),join _ _ _ hw hd,
    div_mul_div_comm,← mul_div_assoc,div_le_iff₀ (by positivity)]
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hq'
  rw [ha,hb,hc,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem plain_cost (hq : 2 ≤ q) (hm : q+1 ≤ n) (hs : q+1 ≤ s) :
    hitCost q n (shiftCost s) := by
  apply (marked_cost hq hm hs).down hq
  linarith only [mul_nonneg (mark_extra hq hm).1 (shift_nonneg (s:=s) (by omega))]

theorem last_cost (hn : 3 ≤ n) (hs : 3 ≤ s) :
    hitCost 2 n (9/8*lastExtra n*shiftCost s) := by
  have hh : hitCost 2 n (9/8*lastExtra n*2) := by
    unfold hitCost lastExtra
    push_cast
    field_simp
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hn
    rw [ha,← sub_nonneg]
    push_cast
    ring_nf
    positivity
  apply hh.down le_rfl
  have he : 0 ≤ lastExtra n := by linarith only [(mark_last hn).1]
  exact mul_le_mul_of_nonneg_left (shift_upper hs) (by positivity)

end Patterns.Weighted.AxisFlow
