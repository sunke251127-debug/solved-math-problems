import Patterns.AxisFlowPackFivePay

/-!
# The short comparison at width five

The score offset lies between zero and three. After shifting
the unused slot count and the hit difference down by one, the
coverage theorem applies throughout the short range. Each branch
returns the same inequality for the forward product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

theorem short_test : FiveShort := by
  intro k s q i j t L hk hs hu hq hr hw hj hl hv ht
  dsimp only
  intro hy
  let d := i-j
  let e := s+1-(q+2*i)
  have hd : 1 ≤ d := by unfold d; omega
  have hi : i=j+d := by unfold d; omega
  have he : e ≤ 3 := by unfold e; omega
  have hh : (s:ℝ)=q+2*((j:ℝ)+d)-1+e := by
    have h : (s:ℝ)+1=q+2*((j:ℝ)+d)+e := by
      exact_mod_cast (show s+1=q+2*(j+d)+e by unfold e; omega)
    linarith only [h]
  have hx := covered (x:=q-1) (t:=t) he (Nat.cast_nonneg (α:=ℝ) j)
    (Nat.cast_nonneg (α:=ℝ) (d-1)) (by omega)
  unfold covers at hx
  rw [show 1+((q-1:ℕ):ℝ) = q by exact_mod_cast (by omega : 1+(q-1) = q),
      show 1+((d-1:ℕ):ℝ) = d by exact_mod_cast (by omega : 1+(d-1) = d)] at hx
  change (1+fiveFee L)*(fiveScaled s q t d-1)^2 ≤
    fiveLimit k s q (q+i) t i j L*fiveScaled s q t d
  rw [hi]
  rcases hx with h|⟨hb,h⟩
  · exact pay false hk hs hu hq (by omega) hd hl hv hh (by simp) h hy
  have hb' : 2*t+4*(d-1) ≤ q-1+2*j := by exact_mod_cast hb
  exact pay true hk hs hu hq (by omega) hd hl hv hh (by intro; omega) h hy

end FiveCheck
end Patterns.Weighted.AxisFlow
