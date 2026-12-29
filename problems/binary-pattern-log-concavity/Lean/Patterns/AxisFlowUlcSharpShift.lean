import Patterns.AxisFlowUlcRetain

/-!
# A uniform shift estimate from four free indices onward

This form is sharper at large s and starts three indices earlier.
The only exceptional shift still needed for the hit rows is s = 3
with an unmarked constant input.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem sharp_join {Q Z W V J I : ℝ} (hs : 4 ≤ s) (hq : 0 ≤ Q) (hy : 0 ≤ y)
    (hu : 0 ≤ x) (hx : x ≤ 1) (hb : 0 ≤ B)
    (h0 : x*y = V) (h1 : I = Q*V+Z)
    (h2 : J*y-I^2 ≤ 2*Q*(W*y-Z*V))
    (h3 : ((s:ℝ)-2)*(W-x*Z)+hitSave s*Q*B^2*y ≤ (2*x*(1-x)+B)*Z) :
    J*y ≤ sharpCost s*I^2 := by
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have ha : 0 < (s:ℝ)-2 := by linarith
  obtain ⟨hc,hp,hk⟩ := hit_save_spec hs
  subst V I
  have he := sharp_scalar hc hp hk hu hx hb (Q*y) Z
  rw [sharpCost,add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ ha]
  linarith only [he,mul_le_mul_of_nonneg_left h2 ha.le,
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ Q*y by positivity)]

theorem HitBase.sharp_shift (h : HitBase f) (hs : 4 ≤ s) (d t : ℕ) :
    (hitSquare d ⊛ hitSquare d ⊛ hitPile f s) (d+(d+t)) * hitPile f s t ≤
      sharpCost s*(hitSquare d ⊛ hitPile f s) (d+t)^2 := by
  obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm 4] at he
  subst s
  refine sharp_join hs (by positivity) (h.pile (m+4) t).le
    (h.ratio_nn (m+4) t) (h.ratio_lt (m+3) t).le
    (show 0 ≤ (d:ℝ)*(1-pileRatio f (m+4) t)^2 by positivity)
    (h.ratio_mul (m+4) t) (square_at f d (m+2) t) (h.mixed d m t) ?_
  rw [show ((m+4:ℕ):ℝ)-2 = (m:ℝ)+2 by push_cast; ring]
  exact h.sharp_sum m d t

end Patterns.Weighted.AxisFlow
