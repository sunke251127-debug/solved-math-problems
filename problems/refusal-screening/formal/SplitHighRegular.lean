import SplitHighGaps
import SplitHighSmall

/-! The regular comparison at every order, with its equality implication. -/
namespace Screening.Split.High
variable {t c B h w d D L X Y Z R a : ℕ}


theorem two_thirds (f : Frame t c B h w) (u : c*t+1 ≤ c*D+D) :
    2*B ≤ 3*D+2 := by
  have hc := f.cap
  have h := f.side
  have b := f.max
  by_cases n : t ≤ D+1
  · omega
  have v : (c-2)*(D+2) ≤ (c-2)*t := Nat.mul_le_mul_left _ (by omega)
  have e : c-2+2=c := by omega
  nlinarith only [v,u,b,congrArg (fun i => i*(D+2)) e,
    congrArg (fun i => i*t) e]

theorem split_shape (f : Frame t c B h w) (p : Regular t c h d D X Y Z) :
    (d=2 ∧ 2*B ≤ 3*D+2) ∨ (d=3 ∧ 2*B ≤ 3*D+5) ∨ 4 ≤ d := by
  have b := f.max
  have k := f.side
  obtain ⟨l,_,a,z,_,_,u⟩ := p
  rcases u with ⟨_,_⟩|u
  · omega
  · have := two_thirds f (show c*t+1 ≤ c*D+D by omega)
    omega

theorem extra_large (f : Frame t c B h w) (b : 16 ≤ B)
    (p : Regular t c h d D X Y Z) (nz : X+Y+Z ≠ 0) :
    0 < extraPay (peak t c) h B d D X Y Z := by
  have r := split_shape f p
  have u := f.size_rel.2.1
  obtain ⟨dd,so,_,k,e,_,_⟩ := p
  have z : 0 < X+Y+Z := by omega
  apply large_pays (unit_scale f) (by exact_mod_cast b) (by exact_mod_cast dd)
    (by exact_mod_cast so) (by exact_mod_cast (show D ≤ B by omega))
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast z)
    (by exact_mod_cast (show Z+D ≤ B by omega))
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show D ≤ Y+d by omega)
  · exact_mod_cast r

theorem dual : DualTest := by
  intro t c B h w d D X Y Z f p
  dsimp only
  have lo := f.size_rel.2.2.2.1
  have g := f.primary
  have dp := p.min
  have dh := p.sorted
  have hp : 0 < (h:ℚ)-1 := by
    have n : (5:ℚ) ≤ h := by exact_mod_cast lo
    linarith
  have id := regular_identity (show 2 < (h:ℚ) by exact_mod_cast (show 2 < h by omega))
    (show 0 < (d:ℚ) by exact_mod_cast (show 0 < d by omega))
    (show 0 < (D:ℚ) by exact_mod_cast (show 0 < D by omega))
    (X:=(X:ℚ)) (Y:=(Y:ℚ)) (Z:=(Z:ℚ)) (by exact_mod_cast p.left)
    (by exact_mod_cast p.right) (peak t c) B w
  by_cases z : X+Y+Z=0
  · have d1 := p.left
    have d2 := p.right
    have r : extraPay (peak t c) h B d D X Y Z = 0 := by
      simp [extraPay,show X=0 by omega,show Y=0 by omega,show Z=0 by omega]
    rw [r,add_zero] at id
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [id];exact sub_nonneg.mpr g.1)
      hp),fun h1 => ?_⟩
    have e := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h1)
    rw [id] at e
    have w1 := g.2 (sub_nonpos.mp e)
    have := f.patch
    exact ⟨by omega,by omega,w1⟩
  · suffices r : (w:ℚ)+1/d+1/D < (peak t c:ℚ)*twoCost B h d D X Y Z from
      ⟨r.le,fun e => (r.not_ge e).elim⟩
    rcases le_or_gt 16 B with b|b
    · apply sub_pos.mp
      apply pos_of_mul_pos_right _ hp.le
      rw [id]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr g.1) (extra_large f b p z)
    exact finite_two f (by omega) p z

end Screening.Split.High
