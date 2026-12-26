import Patterns.BulkWeight
import Patterns.LocalContinuity

/-!
# Keeping the monomer fraction fixed as the weight increases

After cancelling x² the polynomial is positive at zero for every
p ≥ 3. Its first zero need not be located or shown to be unique.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Set

def levelPoly (p : ℕ) (e z x : ℝ) :=
  (1-e^2)*(1-x^p)^2 - 4*e^2*z*x^(p-2)*(1-x)^2

variable {p : ℕ} {x z e w : ℝ}

theorem level_eq (hp : 3 ≤ p) (hx : 0 < x) (h : x < 1) (he : 0 < e) (hz : 0 < z) :
    levelPoly p e z x = 0 ↔ share p x z = e := by
  have hp' : 0 < p := by omega
  have hs : 0 < words p x^2 + 4*z*x^p := by positivity
  have hd := sub_pos.mpr h
  have hi : levelPoly p e z x * x^2 =
      (1-x)^2 * (words p x^2-e^2*(words p x^2+4*z*x^p)) := by
    have hv : x^(p-2)*x^2 = x^p := by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ p)]
    unfold levelPoly words
    field_simp
    linarith only [congrArg (fun v => 4*e^2*z*(1-x)^2*v) hv]
  rw [← mul_eq_zero_iff_right (sq_pos_of_pos hx).ne',hi,
    mul_eq_zero_iff_left (sq_pos_of_pos hd).ne',sub_eq_zero]
  constructor
  · intro hh
    have hh' : share p x z ^ 2 = e^2 := by
      rw [share,div_pow,Real.sq_sqrt hs.le,div_eq_iff hs.ne']
      exact hh
    exact (sq_eq_sq₀ (share_bounds hp' hx h hz).1.le he.le).mp hh'
  intro hh
  have ht := activity hp' hx h hz
  rw [hh] at ht
  linarith only [ht]

theorem transport (hp : 3 ≤ p) (hx : 0 < x) (h : x < 1)
    (he : 0 < e) (he' : e < 1) (hz : 0 < z) (hb : levelPoly p e z x < 0) :
    ∃ y ∈ Ioo 0 x, share p y z = e := by
  have hl : 0 < levelPoly p e z 0 := by
    unfold levelPoly
    rw [zero_pow (by omega : p ≠ 0),zero_pow (by omega : p-2 ≠ 0)]
    nlinarith
  have hc : Continuous (levelPoly p e z) := by unfold levelPoly; fun_prop
  obtain ⟨y,hy,hh⟩ := intermediate_value_Icc' hx.le hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hb.le,hl.le⟩)
  have hy' : 0 < y := hy.1.lt_of_ne (by rintro rfl; exact hl.ne hh.symm)
  have ht : y < x := hy.2.lt_of_ne (by rintro rfl; exact hb.ne hh)
  exact ⟨y,⟨hy',ht⟩,(level_eq hp hy' (ht.trans h) he hz).mp hh⟩

theorem smaller (hp : 3 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) (hw : z < w) :
    ∃ y ∈ Ioo 0 x, share p y w = share p x z := by
  obtain ⟨he,he'⟩ := share_bounds (by omega : 0 < p) hx h hz
  apply transport hp hx h he he' (hz.trans hw)
  have ht := (level_eq hp hx h he hz).mpr rfl
  have hc : 0 < 4*share p x z^2*x^(p-2)*(1-x)^2 := by have := sub_pos.mpr h; positivity
  unfold levelPoly at *
  linarith only [ht,mul_lt_mul_of_pos_left hw hc]

end Patterns.Density.Barrier
