import Patterns.FiniteAxisPoly

/-!
# A sign certificate on the whole positive half-line

A coefficient list starting with nonpositive coefficients followed by
nonnegative ones can only become positive once. Induction with Horner's
rule proves the stronger conclusion that, once positive, its value
cannot decrease. Zeros anywhere in the list are permitted.
-/

namespace Patterns.Weighted.FiniteAxis.IntPoly

def nonpos : Coeff → Bool
  | [] => true
  | a :: f => decide (a ≤ 0) && nonpos f

def nonneg : Coeff → Bool
  | [] => true
  | a :: f => decide (0 ≤ a) && nonneg f

def rising : Coeff → Bool
  | [] => true
  | a :: f => if a ≤ 0 then rising f else nonneg f

def check (a b : Coeff) : Bool :=
  nonpos a || nonpos b || (rising a && rising b)

variable {x y : ℝ} {a b f : Coeff}

theorem value_nonpos (h : nonpos f) (hx : 0 ≤ x) : value x f ≤ 0 := by
  induction f with
  | nil => simp [value]
  | cons a f ih =>
    simp only [nonpos,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [value]
    exact add_nonpos (by exact_mod_cast h.1) (mul_nonpos_of_nonneg_of_nonpos hx (ih h.2))

theorem of_nonneg (h : nonneg f) (hx : 0 ≤ x) (hy : x ≤ y) :
    0 ≤ value x f ∧ value x f ≤ value y f := by
  induction f with
  | nil => simp [value]
  | cons a f ih =>
    simp only [nonneg,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hp,hq⟩ := ih h.2
    rw [value,value]
    exact ⟨add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx hp),
      add_le_add_right (mul_le_mul hy hq hp (hx.trans hy)) _⟩

theorem increasing (h : rising f) (hx : 0 < x) (hy : x ≤ y) (hp : 0 < value x f) :
    value x f ≤ value y f := by
  induction f with
  | nil => simp [value] at hp
  | cons a f ih =>
    rw [rising] at h
    rw [value] at hp
    rw [value,value]
    apply add_le_add_right
    split at h
    · next ha =>
      have hg : 0 < value x f := by
        by_contra! hi
        exact hp.not_ge (add_nonpos (by exact_mod_cast ha)
          (mul_nonpos_of_nonneg_of_nonpos hx.le hi))
      exact mul_le_mul hy (ih h hg) hg.le (hx.le.trans hy)
    obtain ⟨hs,ht⟩ := of_nonneg h hx.le hy
    exact mul_le_mul hy ht hs (hx.le.trans hy)

theorem check_sound (h : check a b) (hx : 0 < x) (hy : x ≤ y)
    (ha : 0 < value x a) (hb : 0 < value x b) :
    0 < value y a ∧ 0 < value y b := by
  simp only [check,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with (h|h)|⟨h₁,h₂⟩
  · exact False.elim (ha.not_ge (value_nonpos h hx.le))
  · exact False.elim (hb.not_ge (value_nonpos h hx.le))
  exact ⟨ha.trans_le (increasing h₁ hx hy ha),hb.trans_le (increasing h₂ hx hy hb)⟩

end Patterns.Weighted.FiniteAxis.IntPoly
