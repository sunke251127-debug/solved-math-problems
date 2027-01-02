import Patterns.LastShiftCount
import Patterns.LongPatternRigidity

/-!
# Continued count identities forced by a constant tail

Cross multiplication keeps the identity meaningful at every
inverse length, even when the actual middle row has zero support.
-/

noncomputable section
namespace Patterns.Weighted.LastShift
open Axis Joint LongPattern Filter Polynomial

variable {P K n : ℕ} {c : Center} {z y : ℝ}

def level (c : Center) (z y : ℝ) : ℝ[X] :=
  specialize z (quotient c).top - C y * specialize z (quotient c).bot

theorem level_eval (c : Center) (z y u : ℝ) :
    (level c z y).eval u = atPair z u (quotient c).top - y * atPair z u (quotient c).bot := by
  rw [level,eval_sub,eval_mul,eval_C,specialize_eval,specialize_eval]

theorem identity_iff (hz : 0 < z) :
    level c z y = 0 ↔ ∀ᶠ n in atTop, 0 < counts c z n c.k ∧ trial c z n = y := by
  have hh : ∀ᶠ n : ℕ in atTop, 0 < counts c z n c.k ∧
      (trial c z n = y ↔ (level c z y).eval (1/(n:ℝ)) = 0) := by
    filter_upwards [(constant_weight z).eventually (supported c hz),
      (constant_weight z).eventually ((quotient c).regular (quotient_origin c hz.le))]
      with n hn he
    refine ⟨hn.1,?_⟩
    change atPair z (1/(n:ℝ)) (quotient c).bot ≠ 0 at he
    have hf : (quotient c).val z (1/(n:ℝ)) = trial c z n := hn.2
    rw [← hf,Fraction.val,div_eq_iff he,level_eval,sub_eq_zero]
  refine ⟨fun h => hh.mono fun n hn => ⟨hn.1,hn.2.mpr (by simp [h])⟩,?_⟩
  intro hs
  by_contra h
  obtain ⟨n,⟨hn,he⟩,hg⟩ := ((hh.and (avoid_roots _ h)).and hs).exists
  exact he (hn.2.mp hg.2)

theorem scaled (c : Center) (z y : ℝ) (n : ℕ) :
    (level c z y).eval (1/(n:ℝ)) * (n:ℝ)^((c.k+degreeShift c)*2) =
      ((c.k:ℝ)+1-y) * extended c z n c.k ^ 2 -
      ((c.k:ℝ)+1) * extended c z n (c.k-1) * extended c z n (c.k+1) := by
  have hk := c.hk
  have he : (n:ℝ)^(c.k-1+degreeShift c)*(n:ℝ)^(c.k+1+degreeShift c) =
      (n:ℝ)^((c.k+degreeShift c)*2) := by
    rw [← pow_add,show c.k-1+degreeShift c+(c.k+1+degreeShift c) =
      (c.k+degreeShift c)*2 by omega]
  have hu : ((n:ℝ)^(c.k+degreeShift c))^2 = (n:ℝ)^((c.k+degreeShift c)*2) :=
    (pow_mul _ _ _).symm
  simp only [level_eval,quotient,map_mul,map_sub,map_add,map_one,map_natCast,map_pow,extended]
  rw [mul_pow,hu]
  conv_rhs =>
    rhs
    rw [mul_assoc ((c.k:ℝ)+1) _ _,mul_mul_mul_comm,he]
  ring

theorem identity (h : level c z y = 0) (n : ℕ) :
    ((c.k:ℝ)+1-y) * extended c z n c.k ^ 2 =
      ((c.k:ℝ)+1) * extended c z n (c.k-1) * extended c z n (c.k+1) := by
  have hh := scaled c z y n
  rw [h,eval_zero,zero_mul] at hh
  exact sub_eq_zero.mp hh.symm

theorem literal (hz : 0 ≤ z) (hn : 1 ≤ n)
    (he : offset c+(c.k+1+rowShift c)*c.p ≤ n) (hi : 0 < counts c z n c.k) :
    (level c z y).eval (1/(n:ℝ)) * (n:ℝ)^((c.k+degreeShift c)*2) =
      (trial c z n - y) * counts c z n c.k ^ 2 := by
  have hs (i : ℕ) (h : i ≤ c.k+1) : extended c z n i = counts c z n i :=
    exact_count hz hn (le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)) _) he)
  rw [scaled,hs _ (by omega),hs _ (by omega),hs _ le_rfl,trial]
  field_simp
  ring

end Patterns.Weighted.LastShift
