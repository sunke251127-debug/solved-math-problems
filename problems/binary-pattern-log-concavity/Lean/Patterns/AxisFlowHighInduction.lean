import Patterns.AxisFlowHighStart

/-!
# The second-moment induction at large activity

The centered difference of a dimer vanishes.
The odd-to-even step is the only place where
the single-step probability bound is used.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRow.moment_step (H : HighRow m p n r s)
    (ha : HighPlace p r (i+2) a) (hh : h ≤ s)
    (ht : HighMoment m p n r i (a+p) h)
    (hu : ∀ d, HighPlace p r (i+1) d → HighMoment m p n r (i+1) d h) :
    HighMoment m p n r (i+2) a h := by
  have hw := H.walk_moment m ha hh hu
  have hz := (H.around_iff m ha.pair hh).mp ht
  have he : highCenter p n i (a+p) h=highCenter p n (i+2) a h := by
    unfold highCenter
    push_cast
    ring
  rw [he] at hz
  have hd := mul_nonneg m.hz (H.row_pos m ha.pair (hh.trans (Nat.le_succ _))).le
  have hm := high_mix (i:=i) (Nat.cast_pos.mpr H.r_pos)
    (by linarith only [H.slots_real]) (H.walk_bounds m ha hh).1 hd
    (fun hi => by rw [← expand_two]; exact H.rare ha hi hh)
  apply (H.around_iff m ha hh).mpr
  rw [expand_two,tier_two,high_around_add,around_scale]
  linarith only [hw,mul_le_mul_of_nonneg_left hz m.hz,
    mul_le_mul_of_nonneg_right hm (sq_nonneg (p:ℝ))]

theorem HighRow.moment (H : HighRow m p n r s)
    (ha : HighPlace p r i a) (hh : h ≤ s) : HighMoment m p n r i a h := by
  induction i using Nat.twoStepInduction generalizing a with
  | zero => exact H.moment_zero m ha hh
  | one => exact H.moment_one m ha hh
  | more i ih ih' =>
    exact H.moment_step ha hh (ih ha.pair) (fun _ hd => ih' hd)

end Patterns.Weighted.AxisFlow
