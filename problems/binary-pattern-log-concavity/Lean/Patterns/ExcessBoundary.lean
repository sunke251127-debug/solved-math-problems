import Patterns.ExcessScale

/-!
# An exact formula including the boundary modification

The boundary case is a sum of two ordinary profiles. One uses
one fewer unit of excess and the other uses one fewer row step.
At zero excess the first term is identically zero.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Finset

variable {u v : ℝ} {r s m n : ℕ}

def front (q x : ℝ) (r s m : ℕ) :=
  if m=0 then 0 else normal q x r s (m-1)

def profile (e : Bool) (q x : ℝ) (r s m : ℕ) :=
  if e then front q x r s m + 2*x*normal q x (r-1) s m else normal q x r s m

def scale (e : Bool) (u v : ℝ) (r m : ℕ) :=
  u^r * v^m / (if e then v else 1)

def quotientAt (e : Bool) (r s m : ℕ) (q x : ℝ) :=
  profile e q x (r-1) (s-1) (m+3) * profile e q x (r+1) (s+1) (m-3) /
    profile e q x r s m ^ 2

def rate (e : Bool) (r s m : ℕ) (q x : ℝ) :=
  4*x^2*(1+q) * (quotientAt e r s m q x - 1)

theorem front_eq (hu : 0 < u) (hv : 0 < v) (hr : m < r)
    (he : 2*n = 2*s+r+1+m) :
    plain (u^2) s n r 1 =
      u^r*v^m/v * front (v^2)⁻¹ (v/(2*u)) r s m := by
  cases m with
  | zero =>
    rw [too_short _ (by omega : 2*n < 2*1+r+2*s),front,if_pos rfl,mul_zero]
  | succ m =>
    rw [normalize (m:=m) (r:=r) (s:=s) (n:=n) (a:=1) hu hv (by omega) (by omega),front,if_neg (by omega),
      Nat.add_sub_cancel,pow_succ v]
    field_simp

theorem back_eq (hu : 0 < u) (hv : 0 < v) (hr : m < r)
    (he : 2*n = 2*s+r+1+m) :
    plain (u^2) s n (r-1) 1 =
      u^r*v^m/v * (2*(v/(2*u))*normal (v^2)⁻¹ (v/(2*u)) (r-1) s m) := by
  rw [normalize (m:=m) (r:=r-1) (s:=s) (n:=n) (a:=1) hu hv (by omega) (by omega),
    show u^r = u^(r-1)*u by rw [← pow_succ,show r-1+1=r by omega]]
  field_simp

theorem literal {Z : ℝ} (w : Model Z) (hu : 0 < u) (hv : 0 < v)
    (hz : w.z = u^2) (e : Bool) (hb : w.boundary = if e then 1 else 0)
    (hr : m < r) (he : 2*n = 2*s+r+(if e then 1 else 0)+m) :
    row w 1 s n r (if e then 1 else 0) =
      scale e u v r m * profile e (v^2)⁻¹ (v/(2*u)) r s m := by
  rw [expand_pos w (show 1 ≤ r by omega),hz,hb]
  cases e
  · simp only [Bool.false_eq_true,if_false,zero_mul,add_zero,scale,div_one,profile]
    have he' : 2*n = 2*s+r+0+m := he
    exact normalize hu hv hr.le (by omega)
  simp only [if_true,one_mul,scale,profile]
  have he' : 2*n = 2*s+r+1+m := he
  rw [front_eq hu hv hr he',back_eq hu hv hr he',mul_add]

theorem scale_pos (e : Bool) (hu : 0 < u) (hv : 0 < v) (r m : ℕ) :
    0 < scale e u v r m := by
  unfold scale
  split <;> positivity

end Patterns.Weighted.Excess
