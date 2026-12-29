import Patterns.AxisFlowHighRange

/-!
# Uniform space and a corrected single-step weight

The loss b charged to a single step retains a
quadratic improvement in the loading parameter.
The same value applies at every recursion level.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

def highDebit (p n s : ℕ) :=
  (s:ℝ)/(2*n)*(1-11/25*loadFactor p n s)

def highWidth (p n s : ℕ) := (p:ℝ)*(1-highDebit p n s)

theorem HighRange.budget (h : HighRange p n r s) :
    (r+1:ℝ)*p+s ≤ 53/50*((p:ℝ)*s) := by
  have ht : (r:ℝ) ≤ (s:ℝ)+1 := by exact_mod_cast h.near
  have hs : (1000:ℝ) ≤ s := by linarith only [h.order_real]
  have ha : (r:ℝ)+1 ≤ 501/500*(s:ℝ) := by linarith only [ht,hs]
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_right h.width_real (Nat.cast_nonneg s),Nat.cast_nonneg (α:=ℝ) s]

theorem HighRange.space (h : HighRange p n r s) :
    16/25*(n:ℝ) ≤ (n:ℝ)-((r:ℝ)+1)*p-s := by
  have hc : 3*((p:ℝ)*s) ≤ n := by exact_mod_cast h.count
  linarith only [hc,h.budget,Nat.cast_nonneg (α:=ℝ) n]

theorem HighRange.debit (h : HighRange p n r s) :
    0 ≤ highDebit p n s ∧ highDebit p n s ≤ 1/100 := by
  have hn := h.positive
  have hs : (s:ℝ)/(2*n) ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [show 3*((p:ℝ)*s) ≤ n by exact_mod_cast h.count,
      mul_le_mul_of_nonneg_right h.width_real (Nat.cast_nonneg s),Nat.cast_nonneg (α:=ℝ) s]
  unfold highDebit
  exact ⟨mul_nonneg (by positivity) (by linarith only [h.load.2]),
    (mul_le_of_le_one_right (by positivity) (by linarith only [h.load.1])).trans hs⟩

theorem HighRange.effective (h : HighRange p n r s) : 0 < highWidth p n s :=
  mul_pos (Nat.cast_pos.mpr h.p_pos) (by linarith only [h.debit.2])

end Patterns.Weighted.AxisFlow
