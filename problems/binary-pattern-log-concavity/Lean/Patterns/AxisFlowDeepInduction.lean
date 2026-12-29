import Patterns.AxisFlowDeepBridge

/-!
# Starting and extending the padded estimates

The induction adds one actual step at a time.
Only the empty row spends the entire reserve.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

theorem deep_zero (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (n : ℕ) :
    DeepCore m p R n 0 := by
  intro a s h hs
  have hu : 2*R*max p 4 ≤ n-a := by
    unfold DeepRoom at h
    rw [zero_mul] at h
    omega
  have hv : (2:ℝ)*R*((max p 4:ℕ):ℝ) ≤ ((n-a:ℕ):ℝ) := by exact_mod_cast hu
  have ht : (s:ℝ) ≤ R := by exact_mod_cast hs
  rw [spread,deep_mean m hp h (show s ≤ 2*R by omega),
    deep_mean m hp h (show s+1 ≤ 2*R by omega),Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  constructor
  · linarith only [hv,ht]
  constructor <;> apply le_of_eq <;> ring

theorem DeepCore.next (h : DeepCore m p R n i) (he : DeepExtension m p R n i)
    (hp : 1 ≤ p) (hr : 1 ≤ R) : DeepCore m p R n (i+1) := by
  intro a s ha hs
  refine ⟨(h (ha.step le_rfl) hs).1.trans (he.bounds hp ha hs).1,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact (he ha hs).variance (deep_pos m hp ha (by omega)) (deep_pos m hp ha (by omega))

end Patterns.Weighted.AxisFlow
