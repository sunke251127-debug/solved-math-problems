import SplitHighMainPay

/-! Uniform comparison with the largest patch. Strictness is retained
when the three consecutive factors are replaced by the middle cube. -/
namespace Screening.Split.High
variable {t c B h w d D L X Y Z R a : ℕ}


/-- Compare every scale with the largest admissible patch.
u is the patch size minus one. -/
structure Scale (A h B η : ℚ) : Prop where
  low : 5 ≤ h
  max : h ≤ B+1
  width : B ≤ 2*(h-1)
  pos : 0 < η
  size : η*B^2 ≤ A

theorem frame_scale (f : Frame t c B h w) (η : ℚ) (pos : 0 < η)
    (size : η*(B:ℚ)^2 ≤ peak t c) : Scale (peak t c) h B η := by
  obtain ⟨_,u,y,z,_⟩ := f.size_rel
  have q : 4 ≤ t := f.order
  refine ⟨by exact_mod_cast z,by exact_mod_cast u,?_,pos,size⟩
  have a : (B:ℚ)+2 ≤ 2*h := by exact_mod_cast (show B+2 ≤ 2*h by omega)
  linarith only [a]

theorem unit_scale (f : Frame t c B h w) : Scale (peak t c) h B 1 := by
  apply frame_scale f _ (by norm_num)
  rw [one_mul,sq]
  exact_mod_cast f.square

variable {A h' B' η a' x u : ℚ}

theorem slope_order (up : u ≤ B') (low : 0 < u) (wide : B' ≤ 2*u)
    (aa : 0 ≤ a') (ab : a' ≤ B') :
    B'*(u+a')^3 ≤ u*(B'+a')^3 := by
  have p := low.trans_le up
  have r : a'^2 ≤ 2*u*B' := by
    rw [sq]
    exact mul_le_mul (ab.trans wide) ab aa (by positivity)
  have n : 0 ≤ u*B'*(B'+u+3*a')-a'^3 := by
    have b : 0 ≤ u*B'*(B'+u+a') := by positivity
    linarith only [b,mul_le_mul_of_nonneg_right r aa]
  linarith only [mul_nonneg (sub_nonneg.mpr up) n]

theorem Scale.Bpos (g : Scale A h' B' η) : 0 < B' := by
  linarith only [g.max,g.low]

theorem Scale.Apos (g : Scale A h' B' η) : 0 < A := by
  have := g.Bpos
  have := g.pos
  exact lt_of_lt_of_le (by positivity) g.size

theorem Scale.compare (g : Scale A h' B' η) (aa : 0 ≤ a') (ab : a' ≤ B') :
    η*B'^3 * cube (h'+a') < A*(h'-1)*(B'+a')^3 := by
  have bp := g.Bpos
  have ep := g.pos
  have up : h'-1 ≤ B' := by linarith only [g.max]
  have hp : 0 < h'-1 := by linarith only [g.low]
  have ch : cube (h'+a') < (h'-1+a')^3 := by
    unfold cube
    linarith only [hp,aa]
  have z := slope_order up hp g.width aa ab
  have b := mul_le_mul_of_nonneg_left z (show 0 ≤ η*B'^2 by positivity)
  have c := mul_le_mul_of_nonneg_right g.size (show 0 ≤ (h'-1)*(B'+a')^3 by positivity)
  have d := mul_lt_mul_of_pos_left ch (show 0 < η*B'^3 by positivity)
  linarith only [b,c,d]

end Screening.Split.High
