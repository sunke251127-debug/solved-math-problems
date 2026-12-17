import Patterns.DimerPad

/-! A two-dimensional separation argument. If no pair of
generators has a nonnegative combination with both test values positive,
the same exclusion holds throughout the cone. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

inductive Hull (S : Coeffs → Prop) : Coeffs → Prop
  | zero : Hull S 0
  | entry {X} (h : S X) : Hull S X
  | add {X Y} (hx : Hull S X) (hy : Hull S Y) : Hull S (X+Y)
  | scale {X} {r : ℝ} (hx : Hull S X) (hr : 0 ≤ r) : Hull S (r • X)

def Two (S : Coeffs → Prop) (P : Coeffs → Prop) :=
  ∀ X, S X → ∀ Y, S Y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → P (a • X+b • Y)

abbrev Test := Coeffs →ₗ[ℝ] ℝ

variable {S : Coeffs → Prop} {X Y : Coeffs} {f g : Test}

theorem Hull.linear (hx : Hull S X) (hf : ∀ Y, S Y → f Y ≤ 0) : f X ≤ 0 := by
  induction hx with
  | zero => simp
  | entry h => exact hf _ h
  | add _ _ ha hb => rw [map_add]; exact add_nonpos ha hb
  | scale _ hr ha =>
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hr ha

theorem Two.one {P : Coeffs → Prop} (h : Two S P) (hx : S X) : P X := by
  simpa using h _ hx _ hx 1 0 zero_le_one le_rfl

private theorem dual (ht : Two S (fun Z => 0 < f Z → g Z ≤ 0))
    (hx : S X) (hy : S Y) (hf : 0 < f X) (hg : f Y ≤ 0) :
    g Y*f X ≤ g X*f Y := by
  have hn := ht.one hx hf
  by_contra! h
  let d := (g Y*f X-g X*f Y)/(1-g X)
  have hu : 0 < 1-g X := by linarith
  have hd : 0 < d := div_pos (sub_pos.mpr h) hu
  have he : d*(1-g X)=g Y*f X-g X*f Y := div_mul_cancel₀ _ hu.ne'
  have hh := ht _ hx _ hy (d-f Y) (f X) (by linarith) hf.le
  simp only [map_add,map_smul,smul_eq_mul] at hh
  have hq : 0 < (d-f Y)*f X+f X*f Y := by linarith only [mul_pos hd hf]
  linarith only [hh hq,he,hd]

theorem Hull.separate (hx : Hull S X)
    (ht : Two S (fun Z => 0 < f Z → g Z ≤ 0)) (hf : 0 < f X) : g X ≤ 0 := by
  obtain ⟨A,ha,hu⟩ : ∃ A, S A ∧ 0 < f A := by
    by_contra! h
    exact hf.not_ge (hx.linear h)
  let T := {r : ℝ | ∃ Y, S Y ∧ 0 < f Y ∧ r=g Y/f Y}
  have hn : T.Nonempty := ⟨_,A,ha,hu,rfl⟩
  have hb (r : ℝ) (hr : r ∈ T) : r ≤ 0 := by
    obtain ⟨Y,hy,hv,rfl⟩ := hr
    exact div_nonpos_of_nonpos_of_nonneg (ht.one hy hv) hv.le
  have he := csSup_le hn hb
  have hv (Y : Coeffs) (hy : S Y) : g Y ≤ sSup T*f Y := by
    rcases lt_trichotomy (f Y) 0 with h|h|h
    · rw [← le_div_iff_of_neg h]
      apply csSup_le hn
      rintro r ⟨Z,hz,hh,rfl⟩
      rw [le_div_iff_of_neg h,div_mul_eq_mul_div,le_div_iff₀ hh]
      exact dual ht hz hy hh h.le
    · have hh := dual ht ha hy hu h.le
      rw [h,mul_zero] at hh ⊢
      exact nonpos_of_mul_nonpos_left hh hu
    exact (div_le_iff₀ h).mp (le_csSup (show BddAbove T from ⟨0,hb⟩) ⟨Y,hy,h,rfl⟩)
  have hw := hx.linear (f:=g-sSup T • f) (fun Y hy => sub_nonpos.mpr (hv Y hy))
  exact (sub_nonpos.mp hw).trans (mul_nonpos_of_nonpos_of_nonneg he hf.le)

end Patterns.Weighted.Dimer
