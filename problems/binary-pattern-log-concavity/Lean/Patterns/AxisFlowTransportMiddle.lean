import Patterns.AxisFlowTransportSixthLong

/-!
# The pair bound for width seven and above

A fixed additive cost covers the lowest widths in this range.
The comparison does not require an upper bound on the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem sixth_cost (hp : 7 ≤ p) (hs : 75 ≤ s) (q t : ℕ) :
    16*boxScale p s^2 ≤ ((t:ℝ)+1)^2*(prevRate p s q t+40000) := by
  have he := sixth_floor hp hs q t
  rw [show (t:ℝ)+2=t+1+1 by ring,show (t:ℝ)+3=t+1+2 by ring,show (t:ℝ)+4=t+1+3 by ring] at he
  have hh := (prev_rate_pos (by omega : 1 ≤ p) s q t).le
  rcases (show t+1 ≤ 4 ∨ 5 ≤ t+1 by omega) with ht|ht
  · exact sixth_short (by linarith only [Nat.cast_nonneg (α:=ℝ) t] : 1 ≤ (t:ℝ)+1) (by exact_mod_cast ht)
      (sixth_scale hp hs) hh he
  exact sixth_long (by exact_mod_cast ht : 5 ≤ (t:ℝ)+1) hh he

theorem sixth_forward (hp : 7 ≤ p) (hs : k ≤ s) (hk : 75 ≤ k) :
    ForwardCertificate p k s 1 40000 := by
  intro q m t _ hq hm
  apply forward_by_length (by omega : 1 ≤ p) (by norm_num) hq hm
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (box_scale_mono hs p) (by norm_num : (0:ℝ) ≤ 16)).trans
    (sixth_cost hp (hk.trans hs) q t)

theorem middle_off_hits (hp : 7 ≤ c.p) (hk : 75 ≤ c.k) : OffHits c 1 40000 :=
  off_of_forward (by omega) (by omega) (by norm_num) (by norm_num)
    (Or.inl le_rfl) (Or.inr ⟨le_rfl,by norm_num⟩)
    (sixth_forward hp (slot_range c).2.1 hk)

theorem middle_pair_gap (hp : 7 ≤ c.p) (hk : 75 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : -(z+10000) ≤ c.gap z := by
  have he := (middle_off_hits hp hk).gap (by norm_num) (by norm_num) hz hi
  linarith only [he]

end Patterns.Weighted.AxisFlow
