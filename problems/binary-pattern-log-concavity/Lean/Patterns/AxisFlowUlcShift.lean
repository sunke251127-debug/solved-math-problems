import Patterns.AxisFlowUlcSave

/-!
# The two-shift inequality for smoothed coefficients

The final scalar estimate uses a completed square. The polynomial form
also covers the zero coefficient. The parameters in the last statement
are the actual width p and the actual index s in U^(s+1).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem wedge_join {Q Z W V J I : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ Q) (hy : 0 ≤ y)
    (hu : 0 ≤ x) (hx : x ≤ 1) (hb : 0 ≤ B)
    (h0 : x*y = V) (h1 : I = Q*V+Z)
    (h2 : J*y-I^2 ≤ 2*Q*(W*y-Z*V))
    (h3 : A*(W-x*Z)+5/16*Q*B^2*y ≤ (2*x*(1-x)+B)*Z) :
    3*A*(J*y-I^2) ≤ 5*I^2 := by
  subst V I
  have he := wedge_scalar hu hx hb (Q*y) Z
  linarith only [he,mul_le_mul_of_nonneg_left h2 ha,
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ Q*y by positivity)]

theorem HitBase.two_shifts (h : HitBase f) (hs : 3 ≤ s) (d t : ℕ) :
    3*((s:ℝ)+2)*((hitSquare d ⊛ hitSquare d ⊛ hitPile f (s+4)) (d+(d+t)) *
      hitPile f (s+4) t - (hitSquare d ⊛ hitPile f (s+4)) (d+t)^2) ≤
        5*(hitSquare d ⊛ hitPile f (s+4)) (d+t)^2 := by
  exact wedge_join (by positivity) (by positivity) (h.pile (s+4) t).le
    (h.ratio_nn (s+4) t) (h.ratio_lt (s+3) t).le
    (show 0 ≤ (d:ℝ)*(1-pileRatio f (s+4) t)^2 by positivity)
    (h.ratio_mul (s+4) t) (square_at f d (s+2) t) (h.mixed d s t) (h.saved hs d t)

theorem HitBase.shift_bound (h : HitBase f) (hp : 2 ≤ p) (hs : 7 ≤ s) (t : ℕ) :
    ((gate p ⊛ gate p) ⊛ (gate p ⊛ gate p) ⊛ hitPile f s) (p-2+(p-2+t)) * hitPile f s t ≤
      (1+5/(3*((s:ℝ)-2)))*((gate p ⊛ gate p) ⊛ hitPile f s) (p-2+t)^2 := by
  have hgate : hitSquare (p-2) = gate p ⊛ gate p := by
    rw [hitSquare,Nat.sub_add_cancel hp]
  obtain ⟨m, he⟩ := Nat.exists_eq_add_of_le (show 4 ≤ s by omega)
  rw [Nat.add_comm 4] at he
  subst s
  have hh := h.two_shifts (s:=m) (by omega) (p-2) t
  rw [hgate] at hh
  push_cast
  have hp' : 0 < 3*((m:ℝ)+4-2) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hp']
  linarith only [hh]

end Patterns.Weighted.AxisFlow
