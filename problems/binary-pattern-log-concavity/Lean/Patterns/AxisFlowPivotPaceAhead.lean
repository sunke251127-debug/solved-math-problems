import Patterns.AxisFlowPivotBalanceEdge

/-!
# Saving one step in the forward estimate

The first possible displacement leaves one unit of length unused.
Apply the one-step rate estimate at the far end of the window before
the comparison at fixed residual length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveLead (s t d : ℕ) :=
  fivePace s*(((t:ℝ)+3*d)*(t+3*d+1))/(((t:ℝ)+1)*(t+2))

def fiveAhead (s q t d : ℕ) :=
  (q:ℝ)/((q:ℝ)+d)*fiveLead s t d

theorem five_lead (hs : 4 ≤ s) (hq : q+2*d ≤ s)
    (hw : q+2*d ≤ u) (hv : v+1 ≤ t+3*d) :
    scoreRate 5 s q t ≤ fiveLead s t d*scoreRate 5 s u v := by
  have hp : 1 ≤ 5 := by decide
  have he := WindowSlope.iterate (by decide : 5 ≤ 5) hs hq t
  obtain ⟨b,hb⟩ : ∃ b, t+3*d=b+1 := ⟨t+3*d-1,by omega⟩
  rw [show (5:ℕ)-2=3 by decide,hb,Nat.cast_succ] at he
  have hh := five_rate_step s (q+2*d) b
  have ha := score_rate_gates hp s (q+2*d) (u-(q+2*d)) b
  rw [Nat.add_sub_of_le hw] at ha
  have ht := ha.trans (score_rate_falls hp s u (by omega : v ≤ b))
  have hp' := five_pace_pos s
  rw [fiveLead,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    show (t:ℝ)+3*d = (b:ℝ)+1 by exact_mod_cast hb]
  linarith only [he,hh,mul_le_mul_of_nonneg_left ht
    (show 0 ≤ fivePace s*((b:ℝ)+1)*(b+2) by positivity)]

theorem PairFrame.five_ahead (F : PairFrame 5 k s r w i j)
    (hr : 2*i+1 ≤ r) (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w j a+(v+2)) :
    (raisedRaw 5 s n r i a).lo*(raisedRaw 5 s n w j a).hi ≤
      fiveAhead s (r-2*i) t (i-j)*
        ((raisedRaw 5 s n r i a).mid*(raisedRaw 5 s n w j a).mid) := by
  have hj := F.lt
  have hk := F.free
  have hb := F.left_le
  have hw := F.near
  have hq : r-2*i-1+2*(i-j) ≤ s := by omega
  have hu : r-2*i-1+2*(i-j) ≤ w-2*j := by omega
  have hx : v+1 ≤ t+3*(i-j) := by unfold sliceStart at ht hv; omega
  exact F.placed_transfer hr ht hv (five_lead (F.score.trans hk) hq hu hx)

end Patterns.Weighted.AxisFlow
