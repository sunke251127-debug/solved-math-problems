import Patterns.ParityExpansion

/-! The loss from the factorial ratio of the pair is captured by a
single rational function. It has opposite signs for the two same-type
pairs. The degree d in this file belongs to the lower neighbor. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative

def baseRatio (d : ℕ) : ℝ :=
  ((d:ℝ)+1)*(d+2)/((d+3)*(d+4))

def extra (z q : ℝ) := z*(1-q^2)^2/(1+z*q^2)^2

def boost (d : ℕ) (q : ℝ) := extra (q^d) q

theorem base_pos (d : ℕ) : 0 < baseRatio d := by unfold baseRatio; positivity

private theorem raw_ratio {C A B z q : ℝ} (d : ℕ) (hc : 0 < C) (ha : 0 < A) (hb : 0 < B)
    (hp : 0 < A*B*(1+z*q^2)/(C*(((d:ℝ)+1)*(d+2)))) :
    (A*(1+z)/C) *
      (A*B^2*(1+z*q^4)/(C*(((d:ℝ)+1)*(d+2))*((d+3)*(d+4)))) /
        (A*B*(1+z*q^2)/(C*(((d:ℝ)+1)*(d+2))))^2 =
    baseRatio d*(1+extra z q) := by
  have hh : 0 < 1+z*q^2 :=
    pos_of_mul_pos_right ((div_pos_iff_of_pos_right (by positivity)).mp hp) (by positivity)
  unfold baseRatio extra
  field_simp
  ring

theorem leading_ratio (u v : Bool) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    let d := size u v k
    let q := contrast x
    Relative.ratio (leading u v x) k =
      baseRatio d*(1+extra (sgn u*q^d) q) := by
  dsimp only
  let d := size u v k
  let q := contrast x
  let z := sgn u*q^d
  let C := 2*(d.factorial:ℝ)
  let A := (1+x)^d
  let B := (1+x)^2
  have hc : 0 < C := mul_pos (by norm_num) (by exact_mod_cast Nat.factorial_pos d)
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have h₀ : leading u v x k=A*(1+z)/C := leading_formula _ _ hx _
  have h₁ : leading u v x (k+1)=A*B*(1+z*q^2)/(C*(((d:ℝ)+1)*(d+2))) := by
    rw [leading_formula _ _ hx,show size u v (k+1)=d+2 by unfold d size; omega,
      Nat.factorial_succ,Nat.factorial_succ,pow_add,pow_add]
    push_cast
    unfold A B C z q
    ring
  have h₂ : leading u v x (k+2)=A*B^2*(1+z*q^4)/
      (C*(((d:ℝ)+1)*(d+2))*((d+3)*(d+4))) := by
    rw [leading_formula _ _ hx,show size u v (k+2)=d+4 by unfold d size; omega,
      Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,
      pow_add,pow_add]
    push_cast
    unfold A B C z q
    ring
  rw [Relative.ratio,h₀,h₁,h₂]
  exact raw_ratio d hc ha hb ((leading_pos _ _ hx _).trans_eq h₁)

theorem word_iff_contrast (u v : Bool) (k : ℕ) {r : ℝ} :
    Test (mass u) (mass v) k r ↔
      ∀ q : ℝ, -1 < q → q < 1 →
        baseRatio (size u v k)*(1+extra (sgn u*q^(size u v k)) q) ≤ r := by
  have e (x : ℝ) (hx : 0 < x) :
      Relative.ratio (leading u v x) k ≤ r ↔
        poly (mass u) (mass v) (x^2) k*poly (mass u) (mass v) (x^2) (k+2) ≤
          r*poly (mass u) (mass v) (x^2) (k+1)^2 := by
    rw [Relative.ratio,div_le_iff₀ (pow_pos (leading_pos u v hx _) _)]
    unfold leading
    constructor
    · intro h
      apply le_of_mul_le_mul_left _ (pow_pos (pow_pos hx u.toNat) 2)
      linarith only [h]
    · intro h
      linarith only [mul_le_mul_of_nonneg_left h (pow_pos (pow_pos hx u.toNat) 2).le]
  constructor
  · intro h q hl hu
    have ht := fraction_pos hl hu
    have hh := (e _ ht).mpr (h _ (pow_pos ht 2))
    rwa [leading_ratio _ _ _ ht,contrast_fraction hl] at hh
  · intro h t ht
    have hx := Real.sqrt_pos.mpr ht
    have hh := h _ (contrast_range hx).1 (contrast_range hx).2
    rw [← leading_ratio _ _ _ hx] at hh
    simpa only [Real.sq_sqrt ht.le] using (e _ hx).mp hh

end Patterns.Parity
