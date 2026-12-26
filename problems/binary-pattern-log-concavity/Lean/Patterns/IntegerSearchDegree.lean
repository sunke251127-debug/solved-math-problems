import Patterns.IntegerSearchReflect

/-!
# Degree of the adjacent cross product

For two polynomials of degree at most M the degrees 2M and 2M-1
cancel. On each pair of monomials of distinct degrees we can factor
off their common power before taking the first difference.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Axis Joint Polynomial

def cross (f g : ℝ[X]) := f.comp (X+1) * g - f * g.comp (X+1)
def step (c : Center) (z : ℝ) := cross (top c z) (bot c z)

theorem power_diff (n : ℕ) : (((X:ℝ[X])+1)^(n+1)-X^(n+1)).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : ((X:ℝ[X])+1).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    have he : ((X:ℝ[X])+1)^(n+1+1)-X^(n+1+1) =
        (X+1)^(n+1)+X*((X+1)^(n+1)-X^(n+1)) := by
      rw [pow_succ _ (n+1),pow_succ X (n+1)]
      ring
    rw [he]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · rw [natDegree_pow]
      exact (Nat.mul_le_mul_left _ hu).trans (by omega)
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)

private theorem mono_pair {i j M : ℕ} (h : j < i) (hi : i ≤ M) (r s : ℝ) :
    (cross (C r * X^i) (C s * X^j)).natDegree ≤ 2*M-2 := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, i=j+(d+1) := ⟨i-j-1,by omega⟩
  have hu : ((X:ℝ[X])+1).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  have he : cross (C r * X^i) (C s * X^j) =
      C (r*s) * ((X+1)^j*X^j) * ((X+1)^(d+1)-X^(d+1)) := by
    simp only [cross,mul_comp,C_comp,pow_comp,X_comp,hd,pow_add,map_mul]
    ring
  rw [he]
  have hl : (((X:ℝ[X])+1)^j).natDegree ≤ j := by
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left _ hu).trans (by omega)
  have hb : (((X:ℝ[X])+1)^j*X^j).natDegree ≤ j+j :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow];omega)
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add le_rfl hb)) (power_diff d)).trans ?_)
  rw [natDegree_C]
  omega

theorem cross_degree {M : ℕ} {f g : ℝ[X]} (hf : f.natDegree ≤ M) (hg : g.natDegree ≤ M) :
    (cross f g).natDegree ≤ 2*M-2 := by
  refine induction_with_natDegree_le (fun a => (cross a g).natDegree ≤ 2*M-2) M
    (by simp [cross]) ?_ ?_ f hf
  · intro i r _ hi
    refine induction_with_natDegree_le
      (fun b => (cross (C r * X^i) b).natDegree ≤ 2*M-2) M (by simp [cross]) ?_ ?_ g hg
    · intro j s _ hj
      rcases lt_trichotomy j i with h|h|h
      · exact mono_pair h hi r s
      · subst j
        have he : cross (C r*X^i) (C s*X^i) = 0 := by
          simp only [cross,mul_comp,C_comp,pow_comp,X_comp]
          ring
        simp [he]
      · have he : cross (C r*X^i) (C s*X^j) = -cross (C s*X^j) (C r*X^i) := by
          unfold cross
          ring
        rw [he,natDegree_neg]
        exact mono_pair h hj s r
    · intro a b _ _ ha hb
      have he : cross (C r*X^i) (a+b) = cross (C r*X^i) a + cross (C r*X^i) b := by
        rw [cross,add_comp,cross,cross]
        ring
      rw [he]
      exact natDegree_add_le_of_degree_le ha hb
  intro a b _ _ ha hb
  have he : cross (a+b) g = cross a g + cross b g := by
    rw [cross,add_comp,cross,cross]
    ring
  rw [he]
  exact natDegree_add_le_of_degree_le ha hb

theorem step_degree (c : Center) (z : ℝ) :
    (step c z).natDegree ≤ 4*(c.k+degreeShift c)-2 := by
  refine (cross_degree (top_degree c z) (bot_degree c z)).trans ?_
  unfold order
  omega

end Patterns.Weighted.IntegerSearch
