import Patterns.DimerUnmarked
import Patterns.DimerTwo

/-! Choose a single position in a list of quadratic factors.
The coefficients of the path derivative give the weights of these choices. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

open PathSpectrum

inductive Pick (p : ℕ) (z : ℝ) : List ℝ → Coeffs → Prop
  | here (a s) : Pick p z (a::s) (raised p (a*z) ⊛ batch p z s)
  | later {s X} (a : ℝ) (hx : Pick p z s X) :
      Pick p z (a::s) (pair p (a*z) ⊛ X)

inductive PickOdd (p : ℕ) (z : ℝ) (s : List ℝ) : Coeffs → Prop
  | first : PickOdd p z s (altered p ⊛ batch p z s)
  | next {X} (hx : Pick p z s X) : PickOdd p z s (step p ⊛ X)

def totalMark (s : List ℝ) := Polynomial.eval 0 (PathSpectrum.marked s)

def selections (p : ℕ) (z : ℝ) (s : List ℝ) :=
  totalMark s • batch p z s+(unitPart ⊛ step p) ⊛ omitOne p z s

theorem Hull.mul {X Y : Coeffs} {S T : Coeffs → Prop} (hx : Hull S X)
    (he : ∀ A, S A → T (Y ⊛ A)) : Hull T (Y ⊛ X) := by
  induction hx with
  | zero => rw [zero_right]; exact .zero
  | entry h => exact .entry (he _ h)
  | add _ _ ha hb => rw [Length.add_right]; exact .add ha hb
  | scale _ hr ha => rw [right_scale]; exact .scale ha hr

theorem Hull.unscale {X : Coeffs} {S : Coeffs → Prop} {c : ℝ} (hc : 0 < c)
    (h : Hull S (c • X)) : Hull S X := by
  have ht := h.scale (inv_pos.mpr hc).le
  rwa [inv_smul_smul₀ hc.ne'] at ht

variable (p : ℕ) (z : ℝ)

theorem total_cons (a : ℝ) (s : List ℝ) :
    totalMark (a::s)=(4-a)+totalMark s := by
  simp [totalMark,PathSpectrum.marked,series_zero,factor]

theorem selection_step (a : ℝ) (s : List ℝ) :
    selections p z (a::s)=
      (4-a) • (raised p (a*z) ⊛ batch p z s)+pair p (a*z) ⊛ selections p z s := by
  rw [selections,total_cons,batch,omitOne,selections,raised,
    Length.add_right,Length.add_right,right_scale,right_scale,
    Length.swap (unitPart ⊛ step p),Length.add_left]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem selection_hull {s : List ℝ} (hs : InRange s) :
    Hull (Pick p z s) (selections p z s) := by
  induction s with
  | nil =>
    have hh : selections p z []=0 := by
      simp [selections,totalMark,PathSpectrum.marked,omitOne,zero_right]
    rw [hh]; exact .zero
  | cons a s ih =>
    rw [selection_step]
    exact ((Hull.entry (Pick.here a s)).scale (sub_nonneg.mpr (hs a (by simp)).2)).add
      ((ih (fun _ h => hs _ (List.mem_cons_of_mem _ h))).mul (fun _ h => Pick.later a h))

theorem odd_selection {s : List ℝ} (hs : InRange s) :
    Hull (PickOdd p z s)
      ((2:ℝ) • (altered p ⊛ batch p z s)+step p ⊛ selections p z s) :=
  ((Hull.entry PickOdd.first).scale (by norm_num : (0:ℝ) ≤ 2)).add
    ((selection_hull p z hs).mul fun _ h => PickOdd.next h)

end Patterns.Weighted.Dimer
