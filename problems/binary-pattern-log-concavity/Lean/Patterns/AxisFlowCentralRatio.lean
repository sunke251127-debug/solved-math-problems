import Patterns.AxisFlowCentralRadius

/-!
# A common radius over two widths

Subtract two widths from the length allowance before
choosing the geometric ratio. This one ratio will work
for both ordinary steps in a two-slot expansion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ}

theorem shared_radius (hp : 55 ≤ p) (hs : 277 ≤ S)
    (hl : 205/1000*p ≤ T) (hu : T ≤ 23/50*p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ 2/3*T ≤ 1+mean p q ∧
      ∀ H : ℝ, T*S-2*p ≤ H+S → q*(H+S) ≤ H := by
  have hp' : 0 < p := by omega
  have hp₀ : 0 < (p:ℝ) := by positivity
  have hp₁ : (55:ℝ) ≤ p := by exact_mod_cast hp
  have hs₀ : 0 < S := by linarith
  let L := T-2*(p:ℝ)/S
  have hd : 2*(p:ℝ)/S ≤ 75/10000*p := by
    rw [div_le_iff₀ hs₀]
    linarith only [mul_le_mul_of_nonneg_left hs hp₀.le,hp₀]
  have hx : 1 < L := by unfold L; linarith only [hl,hd,hp₁]
  have hx₀ : 0 < L := by linarith
  let q := 1-1/L
  have hq : 0 < q := sub_pos.mpr ((div_lt_iff₀ hx₀).mpr (by linarith only [hx]))
  have ht : q < 1 := sub_lt_self _ (by positivity)
  have hw : (1-q)*L = 1 := by rw [show 1-q=1/L by unfold q; ring,div_mul_cancel₀ _ hx₀.ne']
  refine ⟨q,hq,ht,radius_mean hp hq ht hl hu ?_,?_⟩
  · have he : timeScale p q+1/(p:ℝ)/2=L/p := by
      rw [timeScale_eq hp' ht]
      have := sub_pos.mpr ht
      field_simp
      linarith only [hw]
    have he' := congrArg (fun x : ℝ => p*x) he
    dsimp only at he'
    rw [mul_add,← mul_div_assoc,mul_div_cancel₀ _ hp₀.ne',mul_div_cancel₀ _ hp₀.ne'] at he'
    apply le_of_mul_le_mul_left _ hp₀
    rw [mul_sub,mul_div_cancel₀ _ hp₀.ne']
    unfold L at he'
    linarith only [he',hd,hp₁]
  intro H hh
  have he : L*S=T*S-2*p := by unfold L; rw [sub_mul,div_mul_cancel₀ _ hs₀.ne']
  have hg := mul_le_mul_of_nonneg_left (he.le.trans hh) (sub_nonneg.mpr ht.le)
  rw [← mul_assoc,hw] at hg
  linarith only [hg]

end Patterns.Weighted.AxisFlow
