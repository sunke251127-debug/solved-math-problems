import Patterns.SwitchColumn
import Patterns.SwitchRat
import Patterns.SwitchMin

/-! Complete selection rule for the limiting gap of 10 paired with
a descending factor of any two-run length. -/

noncomputable section
namespace Patterns.Weighted.Family
open Switch

variable (w : Family)

theorem descending_default (hb : w.base=true) (hs : w.start=true)
    (K : ℕ) (hK : 1 ≤ K) (hu : K%2=1 ∨ 10 ≤ K) :
    w.baseLimit K < w.baseLimit (K+1) := by
  by_cases he : K%2=0
  · exact (w.descending_even hb hs K hK he).1.mpr
      (compare_tail K (by omega) he w.effective_range.1 w.effective_range.2)
  · exact w.descending_odd hb hs K hK (by omega)

/-- The same four irrational numbers work at every pattern length. -/
theorem descending_switch (K : ℕ) (hK : 1 ≤ K) (he : K%2=0) (hu : K < 10) :
    ∃ t, bracket K t ∧ Irrational t ∧
      ∀ w : Family, w.base=true → w.start=true →
      (w.baseLimit K < w.baseLimit (K+1) ↔ w.effective < t) ∧
      (w.baseLimit K = w.baseLimit (K+1) ↔ w.effective = t) ∧
      (w.baseLimit (K+1) < w.baseLimit K ↔ t < w.effective) := by
  obtain ⟨t,ht,hb⟩ := four_roots K hK he hu
  have ht' : t ≤ 1 := by
    rcases hb with ⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩ <;> linarith
  refine ⟨t,hb,ht.irrational hK he ht',?_⟩
  intro w h₁ h₂
  have hh := w.descending_even h₁ h₂ K hK he
  have hh' := ht.sign hK w.effective_range.1
  exact ⟨hh.1.trans hh'.1,hh.2.1.trans hh'.2.1,hh.2.2.trans hh'.2.2⟩

/-- A four-letter extra can switch only at K=2. Longer extras never switch. -/
theorem descending_long (hb : w.base=true) (hs : w.start=true)
    (K : ℕ) (hK : 1 ≤ K) (hp : 2 ≤ w.a+w.b)
    (he : K≠2 ∨ 3 ≤ w.a+w.b) : w.baseLimit K < w.baseLimit (K+1) := by
  by_cases hu : K%2=1 ∨ 10 ≤ K
  · exact w.descending_default hb hs K hK hu
  obtain ⟨t,ht,_,h⟩ := descending_switch K hK (by omega) (by omega)
  apply (h w hb hs).1.mpr
  have hp' : (2:ℝ) ≤ w.model.p := by
    change (2:ℝ) ≤ (w.a:ℝ)+w.b
    exact_mod_cast hp
  have pos : 0 < w.model.p^2 := by nlinarith
  apply (div_lt_iff₀ pos).mpr
  rcases ht with ⟨rfl,hl,_⟩|⟨rfl,hl,_⟩|⟨rfl,hl,_⟩|⟨rfl,hl,_⟩
  · have hp'' : (3:ℝ) ≤ w.model.p := by
      change (3:ℝ) ≤ (w.a:ℝ)+w.b
      exact_mod_cast (show 3 ≤ w.a+w.b by omega)
    exact w.hz'.trans_lt (lt_of_lt_of_le (by norm_num : (1:ℝ) < 1594320919/10^10 * 9)
      (mul_le_mul hl.le (by nlinarith) (by norm_num) (by linarith)))
  all_goals
    have ht' : 1/4 < t := by linarith
    exact w.hz'.trans_lt (lt_of_lt_of_le (by linarith : 1 < t*4)
      (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)))

theorem descending_rational_ne (hb : w.base=true) (hs : w.start=true)
    (K : ℕ) (hK : 1 ≤ K) (hq : ∃ q : ℚ, (q:ℝ)=w.z) :
    w.baseLimit K ≠ w.baseLimit (K+1) := by
  by_cases hu : K%2=1 ∨ 10 ≤ K
  · exact (w.descending_default hb hs K hK hu).ne
  obtain ⟨t,_,ht,h⟩ := descending_switch K hK (by omega) (by omega)
  intro he
  have hh := (h w hb hs).2.1.mp he
  obtain ⟨q,hq⟩ := hq
  apply ht
  exact ⟨q/((w.a:ℚ)+w.b)^2,by simp [← hh,effective,model,hq]⟩

theorem descending_rational_unique (hb : w.base=true) (hs : w.start=true)
    (K : ℕ) (hK : 1 ≤ K) (hq : ∃ q : ℚ, (q:ℝ)=w.z) :
    ∃! k : ℕ, K ≤ k ∧ w.baseLimit k = w.best false K := by
  have hw : 0 < w.correction false := by simp [correction,model,hb,hs]
  have cut (k : ℕ) (hk : K ≤ k) (h : w.baseLimit k=w.best false K) :
      k=K ∨ k=K+1 := ((w.minimizing_iff false (.inr hw) K k hK hk).mp h).1
  obtain ⟨k,hk,h⟩ := (w.best_isLeast false K hK).1
  change w.baseLimit k=w.best false K at h
  refine ⟨k,⟨hk,h⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  have hl := w.descending_rational_ne hb hs K hK hq
  have he := hj'.trans h.symm
  rcases cut k hk h with rfl|rfl <;> rcases cut j hj hj' with rfl|rfl <;> first
    | rfl
    | exact (hl he).elim
    | exact (hl he.symm).elim

end Patterns.Weighted.Family
