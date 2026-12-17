import Patterns.ThresholdWords

/-! The literal third gap is strictly decreasing in the activity for every
word length at least seven. The comparison includes zero and does not need
an upper bound on either activity. -/

noncomputable section
namespace Patterns.Weighted.Threshold

variable {x z t : ℝ}

private theorem weight_cross (hx : 1 ≤ x) (hz : 0 ≤ z) (ht : z < t) :
    left x z * right x z * center x t ^ 2 <
      left x t * right x t * center x z ^ 2 := by
  let y := x-1
  have hy : 0 ≤ y := sub_nonneg.mpr hx
  have ht' : 0 < t := hz.trans_lt ht
  have hx' : 0 < x := by linarith
  let a := 2*x+8
  have ha : 0 < a := by unfold a; positivity
  let c := (x+3)*(x+4)*(x+5)
  let p := 2*y^3+28*y^2+90*y
  let q := 2*y^4+39*y^3+260*y^2+539*y+60
  let r := 2*y^2+58*y+120
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  have hr : 0 < r := by unfold r; positivity
  have hc : 0 < c := by unfold c; positivity
  apply sub_pos.mp
  have he :
      left x t * right x t * center x z ^ 2 - left x z * right x z * center x t ^ 2 =
        (t-z) * (x*p+(t+z)*q+t*z*a*r+
          c*(x^2*(t^2+t*z+z^2)+2*x*a*t*z*(t+z)+a^2*t^2*z^2)) := by
    unfold left right center p q r c y a
    ring
  rw [he]
  exact mul_pos (sub_pos.mpr ht) (by positivity)

theorem value_antitone (hx : 1 ≤ x) (hz : 0 ≤ z) (ht : z < t) :
    value x t < value x z := by
  have hx' : 0 < x := by linarith
  have ht' : 0 < t := hz.trans_lt ht
  have hc : 0 < center x z := by unfold center; positivity
  have hd : 0 < center x t := by unfold center; positivity
  unfold value numerator denom
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply sub_lt_sub_left
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_lt_mul_of_pos_left (weight_cross hx hz ht)
    (by positivity : 0 < 20*x*(x+4)*(x+1)*(x+2)*(x+3))
  convert h using 1 <;> ring

theorem third_gap_tail {Z : ℝ} (w : Family Z)
    (hb : w.base = true) (hu : w.start = true) (hp : w.a + w.b = 1)
    (m : ℕ) (hm : 1 ≤ m) :
    0 < w.words (m+6) 3 ∧ w.gap false (m+6) 3 = value m w.z := by
  obtain ⟨a,b,c⟩ := three_entries w hb hu hp m
  have hz := w.hz
  have hx : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h : 0 < center m w.z := by unfold center; positivity
  constructor
  · rw [b]; positivity
  · unfold Family.gap
    norm_num only [show 3-1=2 by rfl, show 3+1=4 by rfl, a,b,c,
      Bool.false_eq_true, if_false, Nat.cast_ofNat]
    unfold value denom numerator
    field_simp
    ring

theorem third_strict_anti {Z T : ℝ} (w : Family Z) (v : Family T)
    (hb : w.base = true) (hu : w.start = true) (hp : w.a + w.b = 1)
    (hb' : v.base = true) (hu' : v.start = true) (hp' : v.a + v.b = 1)
    (ht : w.z < v.z) (n : ℕ) (hn : 7 ≤ n) :
    v.gap false n 3 < w.gap false n 3 := by
  obtain ⟨m,hm,rfl⟩ : ∃ m, 1 ≤ m ∧ n = m+6 := ⟨n-6, by omega, by omega⟩
  rw [(third_gap_tail w hb hu hp m hm).2, (third_gap_tail v hb' hu' hp' m hm).2]
  exact value_antitone (by exact_mod_cast hm) w.hz ht

end Patterns.Weighted.Threshold
