import Patterns.AxisFlowTransportMoveEdge

/-!
# One scalar budget and the full comparison

The reverse inequalities hold throughout these four widths.
Use the sharpened early bounds for the two initial lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem move_hits (hp : 5 ≤ c.p) (hu : c.p ≤ 8) (hk : 4 ≤ c.k)
    (he : MoveBudget c.p c.k (orderAt c) (4/5)) : OffHits c (4/5) 0 := by
  have ha : (0:ℝ) ≤ 4/5 := by norm_num
  have hp' : (5:ℝ) ≤ c.p := by exact_mod_cast hp
  have h₁ : 15 ≤ 4/5*(c.p:ℝ)^2 := by linarith only [hp',sq_nonneg ((c.p:ℝ)-5)]
  have h₂ : 12 ≤ 4/5*((c.p:ℝ)*(c.p-1:ℝ)) := by linarith only [hp',sq_nonneg ((c.p:ℝ)-5)]
  apply off_of_frame (by omega) hk
  intro r w i j F
  apply F.pay _ _ ha le_rfl
  · intro h hn _
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    exact F.move_pay hp hu ha he h ht
  · intro h hi _
    exact F.shift_pay hp ha le_rfl h₁ hi h
  · intro h hn
    exact F.move_edge hp hu h (by omega)
  intro h hi
  exact F.reverse_edge h₂ h hi

theorem move_gap (hp : 5 ≤ c.p) (hu : c.p ≤ 8) (hk : 4 ≤ c.k)
    (he : MoveBudget c.p c.k (orderAt c) (4/5)) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(4/5*z) ≤ c.gap z := by
  simpa only [zero_div,add_zero] using (move_hits hp hu hk he).gap (by norm_num) le_rfl hz hi

theorem first_move_strict (hp : 5 ≤ c.p) (hu : c.p ≤ 8)
    (he : 4 ≤ c.k → MoveBudget c.p c.k (orderAt c) (4/5))
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference 1 1 z < c.gap z := by
  rcases le_or_gt z (5/4) with hl|hl
  · exact AxisBand.first_window_strict ⟨hz,hl⟩ hi
  by_contra! hh
  have hf : c.fits 1 1 := ⟨c.hp,c.hk⟩
  have hk := ScoreThree.four_le le_rfl le_rfl (AxisBand.first_cap hz) hf hi hh
  linarith only [move_gap hp hu hk (he hk) hz hi,hh,hl,AxisBand.reference_one z]

end Patterns.Weighted.AxisFlow
