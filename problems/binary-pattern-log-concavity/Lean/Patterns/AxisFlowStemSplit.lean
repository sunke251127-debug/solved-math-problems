import Patterns.AxisFlowStemConstant

/-!
# Ultra-log-concavity to the polynomial degree

Splitting off a negative real root adds one to the order.
A larger order may be used when only an upper bound on the
degree is known.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem real_good {f : ℝ[X]} (hd : f.natDegree ≤ n)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 < eval x f)
    (hr : ∀ w : ℂ, aeval w f=0 → w.im=0) : Four.Good n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hn : f.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hn] at hp ⊢
      exact (constant_good (by simpa using hp 0 le_rfl)).raise (Nat.zero_le _)
    obtain ⟨x,hx,g,hg⟩ := negative_root hn hp hr
    rw [hg] at hp hr hd ⊢
    have hn' : g ≠ 0 := by
      intro h
      simpa [h] using hp 0 le_rfl
    rw [natDegree_mul (X_sub_C_ne_zero x) hn',natDegree_X_sub_C] at hd
    have hs : Four.Good (n-1) g := by
      apply ih (n-1) (by omega) (by omega)
      · intro t ht
        have ha := hp t ht
        rw [eval_mul,eval_sub,eval_X,eval_C] at ha
        exact pos_of_mul_pos_right ha (by linarith)
      intro w hw
      exact hr w (by rw [map_mul,hw,mul_zero])
    have hf : Four.Good 1 (X-C x) := by
      have he : X-C x=Four.linear (-x) 1 := by rw [Four.linear,map_neg,map_one]; ring
      rw [he]
      exact Four.Good.linear (by linarith) zero_le_one
    simpa only [show 1+(n-1)=n by omega] using hf.mul hs

end Stem

end Patterns.Weighted.AxisFlow
