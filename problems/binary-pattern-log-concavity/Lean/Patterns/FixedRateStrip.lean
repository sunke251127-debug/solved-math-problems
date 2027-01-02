import Patterns.FixedRateShort
import Patterns.RecoveryBracket

/-!
# Bounds for the leading coefficients of actual short rows

The height is the binomial degree s plus the number of single
steps. It always exceeds the score by at least three. The
effective slack b is p−4 or p−3 according to the residue.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Joint Recovery

variable {c : Center} {b m v J : ℕ}

def height (c : Center) (m : ℕ) :=
  c.k+degreeShift c+(c.k+rowShift c-2*m)

theorem height_le (h : Space.Strip c m v) : c.k+3 ≤ height c m := by
  have := h.slots
  unfold height
  omega

theorem height_min (h : Space.Strip c m v) : 5 ≤ height c m := by
  have := h.slots
  have := (shifts c).1
  have := height_le h
  omega

theorem literal_short (h : Space.Strip c m v) (hb : b=c.p-4+v)
    (hv : ways (height c m-4) v*J ≤ height c m-3) :
    8*(c.k+1)*(c.k+2)*Space.left c m v*Space.right c m v*J*Recovery.mass (height c m) b ≤
      FixedRate.cost (height c m)*b*(b-1)*(Space.center c m v)^2 := by
  subst b
  let q := c.k+rowShift c-2*m
  let N := q+m
  let T := height c m
  have hr := h.slots
  have hd := (shifts c).1
  have hq : 3 ≤ q := by unfold q; omega
  have hn : N = q+m := rfl
  have hk : c.k ≤ N+m := by unfold N q; omega
  have ht : 2*N-1 ≤ T := by unfold N T q height; omega
  have hw := Space.boundary_le c
  apply short_integer hq hn hk ht h.room hv
  · have he := (bracket (s:=c.k-1+degreeShift c) (r:=c.k-1+rowShift c) (i:=m+1)
      hw (by omega) v).2
    rw [show c.k-1+rowShift c-(m+1)=N-2 by unfold N q; omega,
      show c.k-1+degreeShift c+(c.k-1+rowShift c-2*(m+1))=T-4 by unfold T height; omega] at he
    exact he
  · have he := (bracket (s:=c.k+degreeShift c) (r:=c.k+rowShift c) (i:=m)
      hw (by omega) (c.p-4+v)).1
    rw [show c.k+rowShift c-1-m=N-1 by unfold N q; omega] at he
    exact he
  have he := (bracket (s:=c.k+1+degreeShift c) (r:=c.k+1+rowShift c) (i:=m)
    hw (by omega) (c.p-4+v-2)).2
  rw [show c.k+1+rowShift c-m=N+1 by unfold N q; omega,
    show c.k+1+degreeShift c+(c.k+1+rowShift c-2*m)=T+2 by unfold T height; omega] at he
  exact he

end Patterns.Weighted.FixedRate
