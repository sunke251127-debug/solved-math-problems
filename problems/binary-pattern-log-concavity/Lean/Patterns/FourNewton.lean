import Patterns.FourTrace

/-! Apply the root certificate after reversal and translation.
The order is at most three halves of the depth, rounded down. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable {Z : ℝ} (w : Law Z)

def G : ℕ → ℝ[X]
  | 0 => 1
  | 1 => ((1+X)+1)+C (w.e.toNat:ℝ)*(1+X)^2
  | r+2 => ((1+X)+1)*G (r+1)+C w.z*(1+X)^2*G r

private theorem reverse_eval (r : ℕ) (t : ℝ) (ht : 0 < t) :
    let b : ℂ := 1+(t:ℂ)
    Complex.ofReal (eval t (w.G r))=b^(w.depth r)*eval (1+1/b) (w.P r) := by
  let b : ℂ := 1+(t:ℂ)
  have hb : b ≠ 0 := by
    have hp : 0 < 1+t := by linarith
    simpa [b] using Complex.ofReal_ne_zero.mpr hp.ne'
  have h0 : b^(w.depth 0)*eval (1+1/b) (w.P 0)=1 := by
    cases h : w.e <;> simp [P,h,depth,hb]
  dsimp only
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => rw [h0]; simp [G]
    | 1 =>
      rw [G,eval_add,eval_add,eval_one,eval_add,eval_one,eval_X,eval_mul,
          eval_C,eval_pow,eval_add,eval_one,eval_X,P,eval_add,eval_mul,eval_X,eval_C]
      push_cast
      change b+1+(w.e.toNat:ℂ)*b^2=b^w.depth 1*((1+1/b)*eval (1+1/b) (w.P 0)+_)
      cases h : w.e <;> simp [P,h,depth] <;> field_simp
    | j+2 =>
      rw [G,eval_add,eval_mul,eval_add,eval_add,eval_one,eval_X,eval_mul,eval_mul,
        eval_C,eval_pow,eval_add,eval_one,eval_X]
      simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_pow,
        ih (j+1) (by omega),ih j (by omega)]
      rw [P,eval_add,eval_mul,eval_X,eval_mul,eval_C,
        show w.depth (j+2)=w.depth j+2 by unfold depth; omega,
        show w.depth (j+1)=w.depth j+1 by unfold depth; omega,pow_add,pow_add]
      dsimp [b] at hb
      field_simp

theorem root_eval (r : ℕ) (t : ℝ) (ht : 0 < t) :
    Complex.ofReal (eval t (w.G r))=rootProduct (w.P r).roots t := by
  let b : ℂ := 1+(t:ℂ)
  have hb : b ≠ 0 := by
    simpa [b] using Complex.ofReal_ne_zero.mpr (show (1:ℝ)+t ≠ 0 by positivity)
  have he : factor t=fun x : ℂ => b*(1+1/b-x) := by
    funext x
    change 1+(1-x)*b=b*(1+1/b-x)
    field_simp
    ring
  rw [w.reverse_eval r t ht,(IsAlgClosed.splits (w.P r)).eval_eq_prod_roots_of_monic
    (w.monic_degree r).1,rootProduct,he,Multiset.prod_map_mul]
  rw [show (fun _ : ℂ => b)=Function.const ℂ b by rfl,Multiset.map_const,
    Multiset.prod_replicate,w.roots_card]

theorem good_G (r : ℕ) : Good (3*w.depth r/2) (w.G r) := by
  rw [← w.roots_card]
  exact root_certificate _ (w.roots_right r) (w.roots_conj r) (w.roots_trace r) _ (w.root_eval r)

end Law

end Patterns.Four
