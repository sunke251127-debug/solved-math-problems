import Patterns.AxisFlowReverseBoundProduct

/-!
# The reverse cost in terms of the gate counts

The larger count exceeds the smaller by at most twice
the separation. Monotonicity of the squared excess gives
a bound independent of the row offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace ReverseBound

def cost (q d : ℕ) := 4/(((q:ℝ)+1)*(q+1+2*d))

theorem ratio (hx : 0 < X) (hy : X ≤ Y) (hu : Y ≤ X+2*D) (hd : 0 ≤ D) :
    (Y/X-1)^2 ≤ D^2*(4/(X*(X+2*D)))*(Y/X) := by
  have hh := SlotDelay.extension hx hy hu
  have hp := hx.trans_le hy
  calc
    _ = (Y-X)^2/(X*Y)*(Y/X) := by field_simp
    _ ≤ (X+2*D-X)^2/(X*(X+2*D))*(Y/X) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by field_simp; ring

theorem cost_bound (F : PairFrame p k s r w i j) (hr : 2*i ≤ r) :
    let X := ((r-2*i:ℕ):ℝ)+1
    let Y := (shiftTop (r-2*i) (w-2*j):ℝ)
    (Y/X-1)^2 ≤ ((i:ℝ)-j)^2*cost (r-2*i) (i-j)*(Y/X) := by
  intro X Y
  have hu := F.near'
  have hj := F.lt
  have hx : 0 < X := by unfold X; positivity
  have hy : X ≤ Y := by
    unfold X Y
    exact_mod_cast (show r-2*i+1 ≤ shiftTop (r-2*i) (w-2*j) by unfold shiftTop; omega)
  have hd : Y ≤ X+2*((i-j:ℕ):ℝ) := by
    unfold X Y
    exact_mod_cast (show shiftTop (r-2*i) (w-2*j) ≤ r-2*i+1+2*(i-j) by unfold shiftTop; omega)
  rw [← Nat.cast_sub hj.le]
  exact ratio hx hy hd (by positivity)

theorem excess (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p) (hr : 2*i ≤ r)
    (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+(t+2)) :
    let S := raisedRaw p s n r i a
    let T := raisedRaw p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*cost (r-2*i) (i-j))*(S.mid*T.mid) := by
  obtain ⟨hS,hT⟩ := F.raised a n
  have hd := (F.distance a).1
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show sliceStart p s w j a ≤ n by omega)
  have hs := (raised_mid (s:=s) (n:=n) (r:=r) (i:=i) (a:=a) (by omega : 2 ≤ p)).mpr
    ⟨hr,by omega⟩
  have hh := F.lt
  have hw := F.near
  have hu := (raised_mid (s:=s) (n:=n) (r:=w) (i:=j) (a:=a) (by omega : 2 ≤ p)).mpr
    ⟨by omega,by omega⟩
  exact hS.direct_upper hT (mul_pos hs hu) hl
    (product F hp hr ht hv) (cost_bound F hr)

end ReverseBound

end Patterns.Weighted.AxisFlow
