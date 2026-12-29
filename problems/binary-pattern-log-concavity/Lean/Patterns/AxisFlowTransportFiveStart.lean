import Patterns.AxisFlowTransportFiveLong

/-!
# The initial cubic at width five

At length zero the denominator is one and the numerator is a
single binomial coefficient. Use exact slots when s+q = 5.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_zero_rate (s q : ℕ) :
    prevRate 5 s q 0 = ((s:ℝ)+q+5)*(s+q+4)*(s+q+3)/6 := by
  rw [prevRate,boxes_zero (by decide : 1 ≤ 5),div_one,show 0+(5-2:ℕ)=3 by decide,
    boxes_near (by decide : 3 < 5),Nat.choose_symm_add (a:=s+(q+2)),hit_cubic]
  push_cast
  ring

theorem five_start_poly (hx : 6 ≤ X) :
    81*(X+1)*(X+3) ≤ 32*((X+5)*(X+4)*(X+3)/6) := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ X=6+u := ⟨X-6,by linarith,by ring⟩
  rw [he,← sub_nonneg]
  ring_nf
  positivity

theorem five_start_cost (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k) :
    FiveCost (((k:ℝ)+1)*(q+1)) (prevRate 5 s q 0) 0 := by
  rw [FiveCost,five_zero_rate]
  by_cases h : s+q=5
  · norm_num [show s=4 by omega,show k=4 by omega,show q=1 by omega]
  have hx : 6 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 6 ≤ s+q)
  linarith only [five_start_poly hx,moment_slots hs hr]

end Patterns.Weighted.AxisFlow
