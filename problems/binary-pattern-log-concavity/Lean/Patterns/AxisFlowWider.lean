import Patterns.AxisFlowLongWords

/-!
# A larger actual width absorbs the shifted activity

When p exceeds the reference width, the reduction of the
ordinary weight still leaves at least P. The monotonicity
of the odd gap therefore controls the same-order allowance
at arbitrary activity and any positive score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

theorem keep_width (hp : P < p) (hn : 0 < n) (hl : (3*r+4)*p ≤ n)
    (hs : s ≤ r+1) : (P:ℝ) ≤ p*keep n s := by
  have hh : 2*s*p ≤ n := le_trans (Nat.mul_le_mul_right p (by omega : 2*s ≤ 3*r+4)) hl
  have ht : 2*(s:ℝ)*p ≤ n := by exact_mod_cast hh
  have hu : (P:ℝ)+1 ≤ p := by exact_mod_cast (show P+1 ≤ p by omega)
  have hw : (p:ℝ)*(2*s/n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [ht]
  unfold keep
  linarith only [hu,hw]

theorem common_shifted {Z : ℝ} (m : Model Z) (hp : 4 ≤ p)
    (ho : r%2=1) (hl : (3*r+4)*p ≤ n) (hs : s ≤ r+1) (hk : 0 < keep n s) :
    Common m p n r s (loss r (m.z/((p:ℝ)*keep n s)^2)) := by
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+1 := ⟨r/2,by omega⟩
  have hr : 1 ≤ 2*j+2 := by omega
  have hp' : 1 ≤ p := by omega
  have ha : Room p (2*j+2) n (2*j+2) 0 := (reserve_long hl).fewer (by omega)
  have he := odd_boost m hp hr (by omega : 2*j ≤ 2*j+2) ha hs (half_long hp hl hs) hk
  have hf := tier_pos m hp' (ha.fewer (by omega : 2*j ≤ 2*j+2)) (show s ≤ 2*(2*j+2) by omega)
  have hg := tier_pos m hp' ha (show s ≤ 2*(2*j+2) by omega)
  exact le_trans (mul_le_of_le_one_left (mul_pos hf hg).le
    (show 1-(p:ℝ)/(8*n) ≤ 1 from sub_le_self _ (by positivity))) he

theorem wider_odd (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hw : P < c.p) (hp : 4 ≤ c.p) (hl : LongWord c)
    (ho : slotsAt c % 2 = 1) (hz : 0 ≤ z) : reference P K z < c.gap z := by
  have hk := c.hk
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hd : orderAt c ≤ slotsAt c+1 := by omega
  have hn : 0 < usable c := room_pos c.hp (by omega : 1 ≤ slotsAt c+1)
    (reserve_long (i:=slotsAt c) (p:=c.p) (n:=usable c) hl)
  have hh := keep_width hw hn (r:=slotsAt c) hl hd
  have hp' : 0 < P := hP
  have hu : 0 < keep (usable c) (orderAt c) := by
    by_contra! h
    have hx := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) c.p) h
    exact (not_lt_of_ge (hh.trans hx)) (by positivity)
  have he := common_shifted (c.atWeight z hz).model hp ho (n:=usable c) hl hd hu
  have hx := div_le_div_of_nonneg_left hz (by positivity : 0 < (P:ℝ)^2)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
  have hy := div_nonneg hz (sq_nonneg ((c.p:ℝ)*keep (usable c) (orderAt c)))
  have ht' := target_odd hy hr hs ht
  apply lt_of_le_of_lt (FiniteAxis.le_odd hP hK hz le_rfl (hc.2.trans hr) ho)
  apply lt_of_le_of_lt _ (ht'.trans_lt (word_diagonal c hz hp hl he))
  rcases hx.eq_or_lt with h|h
  · rw [h]
  exact (oddGap_strict (hk.trans hr) hy h).le

end Patterns.Weighted.AxisFlow
