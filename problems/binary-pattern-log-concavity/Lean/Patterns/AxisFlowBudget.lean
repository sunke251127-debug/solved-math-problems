import Patterns.AxisFlowPartialCredit

/-!
# Keeping a positive ordinary weight

A single remaining length budget bounds every
endpoint charge in the recurrence. At least half
the ordinary weight survives.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch

variable {Z : ℝ} {p R n i j a b c s d u v h l t M r : ℕ} {X Y L U : ℝ}

structure Allowance (p n s M : ℕ) : Prop where
  order : 2 ≤ s
  room : M+s < n
  credit_le : credit p n s ≤ 1
  pos : 0 < effective p n s M

theorem allowance (hp : 4 ≤ p) (hs : 2 ≤ s) (hc : (s-1)*(p-1)*(p-3) ≤ 12*n)
    (hn : M+2*s ≤ n) : Allowance p n s M := by
  have hh : (M:ℝ)+2*s ≤ n := by exact_mod_cast hn
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hq : 0 < credit p n s := by
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    have h₂ : 0 < (p:ℝ)-3 := by linarith
    have h₃ : 0 < (s:ℝ)-1 := by linarith
    have h₄ : 0 < n := by omega
    unfold credit
    positivity
  have hu : debit p n s M ≤ 1/2 := by
    rw [debit,div_le_iff₀ (by linarith only [hh,hs'])]
    linarith only [hh,mul_nonneg hq.le (Nat.cast_nonneg (α:=ℝ) s)]
  refine ⟨hs,by omega,credit_le hp hs hc (by omega),?_⟩
  exact mul_pos (by linarith : 0 < (p:ℝ)) (by linarith only [hu])


theorem partial_sum (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 0 (a+(h+p))) (hs : s ≤ R) (hb : a+(h+p) ≤ M) (hc : Allowance p n s M) :
    effective p n s M*twin m p n a s (h+p) ≤
    ∑ t ∈ range p, twin m p n (a+t+1) s h := by
  have hl := partial_single m hp hr (ha.earlier (by omega : a+h/2+p ≤ a+(h+p))) hs hc.order (by omega) hc.room hc.credit_le
  have hu := partial_single m hp hr (ha.earlier (by omega : a+(h+1)/2+p ≤ a+(h+p))) hs hc.order (by omega) hc.room hc.credit_le
  have he := mul_le_mul_of_nonneg_left (twin_add m hp hr ha hs) hc.pos.le
  have hf : (∑ t ∈ range p, twin m p n (a+t+1) s h) =
      ((∑ t ∈ range p, tier m p n 0 (a+h/2+t+1) s) +
       (∑ t ∈ range p, tier m p n 0 (a+(h+1)/2+t+1) s))/2 := by
    rw [← sum_add_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro t _
    rw [twin,show a+t+1+h/2=a+h/2+t+1 by omega,
      show a+t+1+(h+1)/2=a+(h+1)/2+t+1 by omega,div_eq_mul_inv]
  rw [hf]
  linarith only [hl,hu,he]

end Patterns.Weighted.AxisFlow
