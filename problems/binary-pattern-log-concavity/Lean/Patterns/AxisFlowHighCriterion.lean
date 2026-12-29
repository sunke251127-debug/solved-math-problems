import Patterns.AxisFlowHighLoss

/-!
# Two mean estimates sufficient for the original orders

The first inequality controls the denominator.
The second keeps the exact unweighted two-slot
increment and allows a first-order perturbation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

def highMean (m : Model Z) (p n r s : ℕ) : Prop :=
  let U := freeMean (tier m p n (r+1) 0) s
  let V := freeMean (tier m p n (r-1) 0) (s-1)
  U ≤ (n:ℝ)-49/100*((p:ℝ)*s) ∧
    highBase m r-1/20*(p:ℝ)*loadFactor p n s ≤ V-U

theorem high_absorb (hp : 0 < W) (hb : W ≤ B) (hn : 0 < X) (ht : 0 < t)
    (hu : U ≤ X*(1-49/100*t)) (hv : B-1/20*W*t ≤ V-U) :
    U*(1+B/X*(1+19/50*t)) < V := by
  have hh := hp.trans_le hb
  have he := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ B*(1+19/50*t) by positivity)
  have ha : B-1/20*W*t > B*(1-49/100*t)*(1+19/50*t) := by
    linarith only [mul_le_mul_of_nonneg_right hb ht.le,mul_pos hp ht,mul_nonneg hh.le (sq_nonneg t)]
  rw [show U*(1+B/X*(1+19/50*t))=U+U*(B*(1+19/50*t))/X by ring]
  suffices hx : U*(B*(1+19/50*t))/X < V-U by linarith only [hx]
  rw [div_lt_iff₀ hn]
  linarith only [he,mul_lt_mul_of_pos_right ha hn,mul_le_mul_of_nonneg_right hv hn.le]

theorem HighRow.absorb (h : HighRow m p n r s) (he : highMean m p n r s) :
    freeMean (tier m p n (r+1) 0) s*(1+highMargin m p n r s) <
      freeMean (tier m p n (r-1) 0) (s-1) := by
  apply high_absorb (Nat.cast_pos.mpr h.p_pos) h.baselines.1
    (Nat.cast_pos.mpr h.positive) h.toHighRange.load.1 _ he.2
  linarith only [he.1,load_eq h.positive p s]

end Patterns.Weighted.AxisFlow
