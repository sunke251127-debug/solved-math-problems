import Patterns.AxisFlowBalance

/-!
# Integer midpoints for the additive and multiplicative estimates

Rounding up is sufficient for the sum. Rounding down
is sufficient for the product. The two offsets themselves
remain integers even at odd widths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i a b c s d : ℕ}

theorem deep_midpoint_sum (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : DeepRoom p R n i a) (hb : DeepRoom p R n i b) (hc : DeepRoom p R n i c)
    (hs : s ≤ R) (h : a+b ≤ 2*c) :
    2*tier m p n i c s ≤ tier m p n i a s + tier m p n i b s := by
  wlog hab : a ≤ b generalizing a b
  · rw [add_comm]
    exact this hb ha (by omega) (by omega)
  let d := (b-a)/2
  have hd : a+d ≤ b-d := by unfold d; omega
  have hl := (deep_balance m hp hr hi (a:=a) (b:=b-d) (d:=d)
    (hb.earlier (by omega)) hs hd).1
  rw [show b-d+d=b by omega] at hl
  have hn := tier_decreasing m (by omega : 1 ≤ p) hc.basic hs (by unfold d; omega : a+d ≤ c)
  have hu := tier_decreasing m (by omega : 1 ≤ p) hc.basic hs (by unfold d; omega : b-d ≤ c)
  linarith only [hn,hu,hl]

theorem midpoint_sum (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n i a) (hb : Room p R n i b) (hc : Room p R n i c)
    (hs : s ≤ R) (h : a+b ≤ 2*c) :
    2*tier m p n i c s ≤ tier m p n i a s + tier m p n i b s :=
  deep_midpoint_sum m (by omega) hr hi (ha.deep hp) (hb.deep hp) (hc.deep hp) hs h

theorem deep_midpoint_product (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (hb : DeepRoom p R n i b) (hs : s ≤ R) (hab : a ≤ b) (h : 2*c ≤ a+b) :
    tier m p n i a s * tier m p n i b s ≤ tier m p n i c s ^ 2 := by
  let d := (b-a)/2
  have hp' : 1 ≤ p := by omega
  have hd : a+d ≤ b-d := by unfold d; omega
  have hl := (deep_balance m hp hr hi (a:=a) (b:=b-d) (d:=d)
    (hb.earlier (by omega)) hs hd).2
  rw [show b-d+d=b by omega] at hl
  have hc : c ≤ a+d := by unfold d; omega
  have ha' := hb.earlier (by omega : a+d ≤ b)
  have hb' := hb.earlier (by omega : b-d ≤ b)
  rw [sq]
  exact hl.trans (mul_le_mul (tier_decreasing m hp' ha'.basic hs hc)
    (tier_decreasing m hp' hb'.basic hs (hc.trans hd))
    (deep_pos m hp' hb' (by omega)).le (deep_pos m hp' (ha'.earlier hc) (by omega)).le)

theorem midpoint_product (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (hb : Room p R n i b) (hs : s ≤ R) (hab : a ≤ b) (h : 2*c ≤ a+b) :
    tier m p n i a s * tier m p n i b s ≤ tier m p n i c s ^ 2 :=
  deep_midpoint_product m (by omega) hr hi (hb.deep hp) hs hab h

end Patterns.Weighted.AxisFlow
