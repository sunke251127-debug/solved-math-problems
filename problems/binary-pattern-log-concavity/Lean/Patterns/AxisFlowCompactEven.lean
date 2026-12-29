import Patterns.AxisFlowCompactRetention

/-!
# Absorbing the even boundary at bounded weight

Even slots only require an allowance when the
boundary is present. The corresponding order then
equals the actual score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ} {x y z u v : ℝ}

theorem deep_even_margin (m : Model Z) (hp : 1 ≤ p) (hw : p ≤ 54)
    (hi : 1000000000000000000 ≤ 2*j+2) (ha : DeepRoom p (2*j+3) n (2*j+3) 0)
    (hs : s ≤ 2*j+3) (hd : 12*s ≤ n) (hc : Half p n (2*j+2) 0 s)
    (hm : m.boundary ≤ 1) (hz : 1 ≤ m.z) (hu : m.z ≤ 1530650) :
    tier m p n (2*j+1) 0 s * tier m p n (2*j+3) 0 s ≤
    (1+1/(((2*j+2:ℕ):ℝ)*(((2*j+2:ℕ):ℝ)+2)))*tier m p n (2*j+2) 0 s ^ 2 := by
  have hr : 1 ≤ 2*j+3 := by omega
  have hn := room_pos (by omega : 1 ≤ p) hr ha.basic
  have hb := ha.fewer (by omega : 2*j+2 ≤ 2*j+3)
  have hk := (compact_keep hn hd).1
  have ht := deep_retention m hp hr hb hs hc (by linarith only [hk])
  have he : (2*j+2)*p/2 = j*p+p := by
    rw [show (2*j+2)*p=2*(j*p+p) by ring]
    omega
  rw [show 0+(2*j+2)*p/2=0+j*p+p by omega] at ht
  have hf := deep_determinant m hp hw hr (by omega : 2*j+1 ≤ 2*j+3) ha hs hm hz
  have hx := deep_allowance hi (div_nonneg m.hz (sq_nonneg _)) (extended_argument hp hu hn hd)
  rw [deltaRow] at hf
  linarith only [ht,hf,mul_le_mul_of_nonneg_right hx (sq_nonneg (tier m p n (2*j+2) 0 s))]

theorem compact_even_margin (m : Model Z) (hp : 4 ≤ p) (hw : p ≤ 54)
    (hi : 1000000000000000000 ≤ 2*j+2) (ha : Room p (2*j+3) n (2*j+3) 0)
    (hs : s ≤ 2*j+3) (hd : 12*s ≤ n) (hc : Half p n (2*j+2) 0 s)
    (hm : m.boundary ≤ 1) (hz : 1 ≤ m.z) (hu : m.z ≤ 1530650) :
    tier m p n (2*j+1) 0 s * tier m p n (2*j+3) 0 s ≤
    (1+1/(((2*j+2:ℕ):ℝ)*(((2*j+2:ℕ):ℝ)+2)))*tier m p n (2*j+2) 0 s ^ 2 :=
  deep_even_margin m (by omega) hw hi (ha.deep hp) hs hd hc hm hz hu

end Patterns.Weighted.AxisFlow
