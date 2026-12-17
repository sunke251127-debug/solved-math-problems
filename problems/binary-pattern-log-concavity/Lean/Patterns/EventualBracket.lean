import Patterns.EventualColumns

/-! Rational certificates for the sign at an irrational critical weight.
The recurrence and comparisons reduce inside the kernel. -/

noncomputable section
namespace Patterns.Weighted.Eventual
open Switch Low

/-- Integer evaluations of the two consecutive polynomials, after scaling. -/
def pair (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,b)
  | i+1 =>
    let v := pair a b i
    (v.2,b*v.2+a*b*v.1)

private theorem pair_eq {a b : ℕ} (hb : 0 < b) (i : ℕ) :
    ((pair a b i).1:ℝ) = (b:ℝ)^i * pol (a/b) i ∧
    ((pair a b i).2:ℝ) = (b:ℝ)^(i+1) * pol (a/b) (i+1) := by
  induction i with
  | zero => simp [pair,pol]
  | succ i ih =>
    refine ⟨ih.2,?_⟩
    rw [pair]
    dsimp only
    push_cast
    rw [ih.1,ih.2,pol.eq_3,pow_succ (b:ℝ) (i+1),pow_succ (b:ℝ) i]
    field_simp

private theorem integer_sign {a b : ℕ} (hb : 0 < b) (j : ℕ) :
    oddGap j (a/b) * ((pair a b j).1:ℝ)^2 =
      scale 1 j * (((pair a b j).1:ℝ)^2 - ((j:ℝ)+1) * (a*b)^j) := by
  have hp := pol_pos (by positivity : 0 ≤ (a:ℝ)/b) j
  rw [oddGap,loss,(pair_eq hb j).1,mul_pow,div_pow,mul_pow]
  field_simp

theorem bracket {a b d j : ℕ} (hd : 0 < d) (hj : 1 ≤ j)
    (hl : (j+1)*(a*d)^j < (pair a d j).1^2)
    (hu : (pair b d j).1^2 < (j+1)*(b*d)^j)
    {t : ℝ} (ht : 0 < t) (he : oddGap j t = 0) : (a:ℝ)/d ≤ t ∧ t ≤ (b:ℝ)/d := by
  have h₁ : ((j:ℝ)+1)*(a*d)^j < ((pair a d j).1:ℝ)^2 := by exact_mod_cast hl
  have h₂ : ((pair b d j).1:ℝ)^2 < ((j:ℝ)+1)*(b*d)^j := by exact_mod_cast hu
  have hq : 0 < scale 1 j := by unfold scale; positivity
  constructor
  · by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg
      ((oddGap_strict hj ht.le h).trans_eq he).le (sq_nonneg ((pair a d j).1:ℝ))
    rw [integer_sign hd] at hh
    exact (mul_pos hq (sub_pos.mpr h₁)).not_ge hh
  · by_contra! h
    have hh := mul_nonneg
      (he.symm.trans_lt (oddGap_strict hj (by positivity) h)).le (sq_nonneg ((pair b d j).1:ℝ))
    rw [integer_sign hd] at hh
    exact (mul_neg_of_pos_of_neg hq (sub_neg.mpr h₂)).not_ge hh

def bound (P j : ℕ) (a b : ℝ) :=
  let m := (j:ℝ)+1
  let y := 1/(1+4*b)
  ((P+1:ℝ)*(m+1)+2*m*y)^2 - m*(m-1)^2*(1/(1+4*a))*(m+1-y)

theorem criterion_bounds (P j : ℕ) {a b t : ℝ}
    (ha : 0 ≤ a) (h : a ≤ t ∧ t ≤ b) :
    bound P j a b ≤ criterion P j t ∧ criterion P j t ≤ bound P j b a := by
  let m := (j:ℝ)+1
  have ht := ha.trans h.1
  have hb := ht.trans h.2
  have h₁ : (1:ℝ)/(1+4*t) ≤ 1/(1+4*a) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [h.1])
  have h₂ : (1:ℝ)/(1+4*b) ≤ 1/(1+4*t) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [h.2])
  have h₃ : (1:ℝ)/(1+4*a) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₄ : 0 ≤ (j:ℝ)+1+1-1/(1+4*a) := by linarith
  have h₅ : 0 ≤ (j:ℝ)+1+1-1/(1+4*t) := by linarith
  have h₆ : 0 ≤ (j:ℝ)+1+1-1/(1+4*b) := by linarith
  unfold bound criterion check
  dsimp only
  constructor <;> gcongr

end Patterns.Weighted.Eventual
