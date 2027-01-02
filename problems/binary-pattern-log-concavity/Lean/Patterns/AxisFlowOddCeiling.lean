import Patterns.AxisFlowBaselineBand
import Patterns.AxisFlowProfileSteps

/-!
# How the monomer count can grow with the odd index

The coordinate representation bounds the relative
increase by the ratio of the two indices plus one.
The unmarked model is used at both indices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Axis

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem mean_coord (m : Model Z) (hp : m.p = (p:ℝ)) (hb : m.boundary = 0)
    (ho : j%2=1) :
    monomers m j + coord p m.z = ((j:ℝ)+1)*upper j (coord p m.z) := by
  have hy : Eventual.y m = coord p m.z := by rw [Eventual.y,disc,hp,coord]
  rw [monomers_ratio m hb,ratio_parity m hb,if_neg (by omega : j%2≠0),hy,sub_add_cancel]

theorem mean_move (m : Model Z) (hp : m.p = (p:ℝ)) (hb : m.boundary = 0)
    (hj : j%2=1) (hr : r%2=1) (hi : j ≤ r) :
    ((j:ℝ)+1)*(monomers m r+coord p m.z) ≤
      ((r:ℝ)+1)*(monomers m j+coord p m.z) := by
  have hp' : 1 ≤ p := by
    have hh := m.hp
    rw [hp] at hh
    exact_mod_cast hh
  have hl : upper r (coord p m.z) ≤ upper j (coord p m.z) := by
    clear hr
    induction r,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ r hi ih =>
      exact (upper_falls (coord_mem hp' m.hz) r).trans ih
  rw [mean_coord m hp hb hr,mean_coord m hp hb hj]
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((j:ℝ)+1)*(r+1))]

theorem fixed_upper (hy : y ∈ Set.Icc (0:ℝ) 1) (hv : 0 ≤ v) (he : y=v^2) (i : ℕ) :
    ((i:ℝ)+1)*(upper i y-v) ≤ 1 := by
  induction i with
  | zero => simp only [upper,Nat.cast_zero,zero_add,one_mul]; linarith
  | succ i ih =>
    have ha := upper_pos hy i
    have hb : v ≤ upper i y := by
      have h := mul_nonneg ha.le (width_nonneg hy i)
      nlinarith only [ha,h,he,paired hy i,hv]
    have hh := mul_nonneg (show 0 ≤ ((i:ℝ)+2)*v by positivity) (sub_nonneg.mpr hb)
    rw [Nat.cast_succ,upper,step]
    apply le_of_mul_le_mul_right _ (show 0 < 1+upper i y by positivity)
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [ih,hv,hh,congrArg (((i:ℝ)+2) * ·) he]

end Patterns.Weighted.AxisFlow
