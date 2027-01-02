import Patterns.RayMoments

/-!
# Expansion of the symmetric product

In the critical case p = k all first moments cancel. The remaining
quadratic term has a fixed sign and does not depend on the common shift.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Eventual Second

def ratioAt (p a k n : ℕ) :=
  factorAt a k n * factorAt (a+p) (k+2) n / (average p a (k+1) n)^2

def quad (k : ℕ) (a p : ℝ) :=
  pairs k a + pairs (k+2) (a+p) + offsetSum k a * offsetSum (k+2) (a+p) -
    (2 * midTwo (k+1) a p + (midOne (k+1) a p)^2) -
    (p-k)*(2 * midOne (k+1) a p)

def curvature (k : ℕ) : ℝ :=
  ((k:ℝ)+1)^2 * (((k:ℝ)+1)^2+2) / 12

theorem drift (k : ℕ) (a p : ℝ) :
    offsetSum k a + offsetSum (k+2) (a+p) - 2 * midOne (k+1) a p = p-k := by
  unfold midOne offsetSum
  push_cast
  ring

theorem quad_diagonal (k : ℕ) (a : ℝ) : quad k a k = -curvature k := by
  unfold quad midOne midTwo pairs offsetSum curvature
  push_cast
  ring

theorem ratio_exp {p : ℕ} (hp : 1 ≤ p) (a k : ℕ) :
    Expands (ratioAt p a k) 1 ((p:ℝ)-k) (quad k a p) := by
  have ht := (term_coeff a k).mul (term_coeff (a+p) (k+2))
  have hb := (average_coeff hp a (k+1)).mul (average_coeff hp a (k+1))
  simp only [mul_one,one_mul,Nat.cast_add] at ht hb
  have h := ht.div hb
  rw [show midOne (k+1) a p + midOne (k+1) a p = 2*midOne (k+1) a p by ring,
    drift] at h
  change Expands (fun n => factorAt a k n * factorAt (a+p) (k+2) n /
    (average p a (k+1) n)^2) _ _ _
  simp only [sq,quad,two_mul] at h ⊢
  exact h

end Patterns.Weighted.Ray
