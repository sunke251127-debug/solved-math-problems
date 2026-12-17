import Patterns.FourOrder

/-! Propagation uses only the two active rows and the three comparisons. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open Length

variable {p q : Coeffs} {z : ℝ}

theorem aux_eq (z : ℝ) (p q : Coeffs) : aux z p q=blend z (shift p) (shift q) := by
  funext i; cases i <;> simp [aux,blend,shift]

theorem advance_eq (z : ℝ) (p q : Coeffs) :
    advance z p q=shift q+shift (aux z p q) := by
  funext i; cases i <;> simp [advance,shift]

theorem advance_full (z : ℝ) (p q : Coeffs) :
    advance z p q=blend z (shift (shift p)) (shift q+shift (shift q)) := by
  rw [advance_eq,aux_eq]
  funext i
  cases i <;> simp [shift,blend]
  ring

private theorem mix_right {a b c : Coeffs} (hz : 0 ≤ z)
    (ha : Precedes c a) (hb : Precedes c b) : Precedes c (blend z a b) := by
  intro i j hij
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left (ha i j hij) hz,hb i j hij]

private theorem mix_left {a b c : Coeffs} (hz : 0 ≤ z)
    (ha : Precedes a c) (hb : Precedes b c) : Precedes (blend z a b) c := by
  intro i j hij
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left (ha i j hij) hz,hb i j hij]

private theorem pull {a b : Coeffs} (hz : z ≤ 1)
    (h : Precedes a b) : Precedes (a+b) (blend z a b) := by
  intro i j hij
  simp only [Pi.add_apply,blend]
  linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (h i j hij))]

theorem Coupled.next (h : Coupled z p q) (hp : Active p) (hq : Active q)
    (hz : 0 ≤ z) (hu : z ≤ 1) : Coupled z q (advance z p q) := by
  have hv : Active (aux z p q) := (hp.blended hq hz).shifted
  have hr : Active (advance z p q) := (hq.plus hv).shifted
  have hvq : Precedes (aux z p q) (shift q) :=
    shifts (mix_left hz h.before (refl q))
  have hq₁ := chain hq hv hq.shifted h.middle hvq
  have h₁ : Precedes (shift q) (advance z p q) := shifts (later (refl q) h.middle)
  have h₂ : Precedes (advance z p q) (shift (shift q)) := shifts (earlier hq₁ hvq)
  have hqr := chain hq hq.shifted hr hq₁ h₁
  refine ⟨hqr,?_,mix_right hz h₁ (shifts hqr)⟩
  have h₃ : Precedes (advance z p q) (blend z (shift q) (shift (shift q))) := by
    rw [advance_full]
    apply mix_left hz _ (pull hu (shifts hq₁))
    have he := shifts h.after
    rwa [← show aux z q (shift q)=blend z (shift q) (shift (shift q)) from aux_eq _ _ _]
  have h₄ := chain hr hq.shifted.shifted hv.shifted.shifted h₂ (shifts (shifts h.middle))
  have he : aux z q (advance z p q)=blend z (shift q) (shift (shift q))+
      shift (shift (aux z p q)) := by
    rw [advance_eq]
    funext i
    cases i with
    | zero => simp [aux,blend,shift]
    | succ i => cases i <;> simp [aux,blend,shift,add_assoc]
  rw [he]
  exact later h₃ h₄

end Patterns.Four
