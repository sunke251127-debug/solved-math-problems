import Patterns.BesselBase

/-! A three-term relation for two exponentially tilted Bessel weights.
The algebra below takes place coefficient by coefficient on the diagonal
i+j=k. No facts about special functions are required. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

local infixr:67 " ⊛ " => convolve

def coefA (a x : ℝ) := x*(a+x-2)*(a+x-1)*(2*a+x-2)
def coefB (a x : ℝ) := (a+x-2)*(2*a+2*x-3)

private def once (a : ℝ) (f : Coeffs) (i : ℕ) := quad a i * f i
private def twice (a : ℝ) (f : Coeffs) (i : ℕ) := quad a i * quad a (i-1) * f i

private theorem diagonal (a i j x y : ℝ) :
    coefA a (i+j) * (x*y) +
      (quad a i*quad a (i-1)*x*y-2*(quad a i*x*(quad a j*y))+
       x*(quad a j*quad a (j-1)*y)) =
    coefB a (i+j) * (quad a i*x*y + x*(quad a j*y)) := by
  unfold quad coefA coefB
  ring

private theorem combine (a : ℝ) (f g : Coeffs) (k : ℕ) :
    coefA a k * (f ⊛ g) k +
      ((twice a f ⊛ g) k-2*(once a f ⊛ once a g) k+(f ⊛ twice a g) k) =
    coefB a k * ((once a f ⊛ g) k + (f ⊛ once a g) k) := by
  simp only [convolve,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hh := diagonal a i (k-i : ℕ) (f i) (g (k-i))
  rwa [← Nat.cast_add,Nat.add_sub_of_le (by have := mem_range.mp hi; omega)] at hh

private theorem lower {f u : Coeffs} {t : ℝ} (hz : u 0=0)
    (hs : ∀ i, u (i+1)=t*f i) (g : Coeffs) (k : ℕ) :
    (u ⊛ g) (k+1)=t*(f ⊛ g) k := by
  unfold convolve
  rw [sum_range_succ',hz,zero_mul,add_zero,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hs,Nat.succ_sub_succ_eq_sub,mul_assoc]

private theorem once_conv {a : ℝ} (ha : 0 < a) (t : ℝ) (g : Coeffs) (k : ℕ) :
    (once a (bweight a t) ⊛ g) (k+1)=t*(bweight a t ⊛ g) k := by
  apply lower
  · simp [once,quad]
  · intro i
    simpa only [once,Nat.cast_succ] using bweight_step ha t i

private theorem twice_conv {a : ℝ} (ha : 0 < a) (t : ℝ) (g : Coeffs) (k : ℕ) :
    (twice a (bweight a t) ⊛ g) (k+2)=t^2*(bweight a t ⊛ g) k := by
  have h (i : ℕ) : twice a (bweight a t) (i+1)=t*once a (bweight a t) i := by
    simp only [twice,once,Nat.cast_succ,add_sub_cancel_right]
    linarith only [congrArg (fun x => quad a i*x) (bweight_step ha t i)]
  rw [lower (by simp [twice,quad] : twice a (bweight a t) 0=0) h g (k+1),
    once_conv ha,sq,mul_assoc]

theorem bessel_recurrence {a : ℝ} (ha : 0 < a) (t : ℝ) (k : ℕ) :
    let P := poly (bessel a) (bessel a) t
    coefA a (k+2) * P (k+2) + (1-t)^2*P k = coefB a (k+2) * (1+t)*P (k+1) := by
  have hh := combine a (bweight a t) (bweight a 1) (k+2)
  rw [twice_conv ha,once_conv ha,Length.comm _ (twice _ _),twice_conv ha,
    Length.comm _ (once _ _),once_conv ha,once_conv ha,once_conv ha,Length.comm (bweight a 1) (bweight a t),bweight_one] at hh
  push_cast at hh
  dsimp only [poly]
  change coefA a (k+2) * (bweight a t ⊛ bessel a) (k+2) +
    (1-t)^2*(bweight a t ⊛ bessel a) k =
    coefB a (k+2) * (1+t)*(bweight a t ⊛ bessel a) (k+1)
  linarith only [hh]

end Patterns.Relative
