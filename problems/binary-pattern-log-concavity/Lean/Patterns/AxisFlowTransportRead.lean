import Patterns.AxisFlowTransportShortEdge

/-!
# Literal counts at a residual length

The four identities use a common starting length for each
column. This keeps the two missing lengths in natural arithmetic.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem raw_mid_at (hp : 2 ≤ p) (hi : 2*i ≤ r) (hn : n = sliceStart p s r i a + t) :
    (rawSlice p s n r i a).mid = ((r-i).choose i:ℝ)*boxes p s (r-2*i) t :=
  hit_core_count hp hi hn

theorem raw_lo_at (hp : 2 ≤ p) (hs : 1 ≤ s) (hi : 2*i+1 ≤ r)
    (hn : n+2 = sliceStart p s r i a + t) :
    (rawSlice p s n r i a).lo =
      ((r-i-1).choose i:ℝ)*boxes p (s-1) (r-2*i-1) t := by
  unfold sliceStart at hn
  have he := hit_core_count (n:=n) (t:=t) (b:=a) (s:=s-1) hp
    (by omega : 2*i ≤ r-1) (by omega)
  rw [show r-1-i = r-i-1 by omega,show r-1-2*i = r-2*i-1 by omega] at he
  exact he

theorem raw_hi_at (hp : 2 ≤ p) (hi : 2*i ≤ r+1) (hn : n = sliceStart p s r i a + 2+t) :
    (rawSlice p s n r i a).hi =
      ((r-i+1).choose i:ℝ)*boxes p (s+1) (r+1-2*i) t := by
  unfold sliceStart at hn
  have he := hit_core_count (n:=n) (t:=t) (b:=a) (s:=s+1) hp hi (by omega)
  rw [show r+1-i = r-i+1 by omega] at he
  exact he

theorem raw_prev_at (hp : 2 ≤ p) (hi : 1 ≤ i) (hr : 2*i ≤ r+1)
    (hn : n+(p-2) = sliceStart p s r i a + t) :
    (rawSlice p s n r i a).prev =
      ((r-i+1).choose (i-1):ℝ)*boxes p s (r+2-2*i) t := by
  unfold sliceStart at hn
  have hi' : (p-2)*(i-1)+(p-2)=(p-2)*i := by rw [← Nat.mul_succ,show (i-1).succ=i by omega]
  have he := hit_core_count (n:=n) (t:=t) (b:=a) (s:=s) hp
    (by omega : 2*(i-1) ≤ r) (by omega)
  rw [show r-(i-1)=r-i+1 by omega,show r-2*(i-1)=r+2-2*i by omega] at he
  exact he

end Patterns.Weighted.AxisFlow
