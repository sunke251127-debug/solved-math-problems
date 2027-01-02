import Patterns.AxisFlowHighSpace

/-!
# Bounding an odd row by the preceding even row

Expand the first tile and retain the full weight
of a possible marked edge at the last slot. The
bound grows linearly with the number of pairs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.walk_bounds (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r (i+1) a) (hh : h ≤ s) :
    0 ≤ walk m p n i a h ∧ walk m p n i a h ≤ (p:ℝ)*tier m p n i a h := by
  obtain ⟨hl,hu⟩ := walk_limits m H.p_pos (ha.room H) (hh.trans H.upper)
  have ht := H.row_pos m (ha.step le_rfl) (hh.trans (Nat.le_succ _))
  exact ⟨(mul_nonneg (Nat.cast_nonneg p) ht.le).trans hl,hu⟩

theorem HighRange.jump (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r (i+2) a) (hh : h ≤ s) :
    m.z*tier m p n i (a+p) h ≤ tier m p n (i+2) a h := by
  rw [expand_two]
  exact le_add_of_nonneg_left (H.walk_bounds m ha hh).1

theorem HighRow.odd_upper (H : HighRow m p n r s) (ha : HighPlace p r (2*j+1) a)
    (hh : h ≤ s) :
    tier m p n (2*j+1) a h ≤ ((j:ℝ)+2)*p*tier m p n (2*j) a h := by
  induction j generalizing a with
  | zero =>
    have hp := H.row_pos m (ha.drop (Nat.zero_le _)) (hh.trans (Nat.le_succ _))
    have hb : m.boundary ≤ (p:ℝ) := H.edge.trans (by exact_mod_cast H.p_pos)
    have hw := (H.walk_bounds m ha hh).2
    simp only [Nat.mul_zero,Nat.cast_zero,zero_add] at hw ⊢
    rw [expand_one]
    linarith only [hw,mul_le_mul_of_nonneg_right hb hp.le]
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega] at ha ⊢
    have ht := ih ha.pair
    have hd := H.jump m (ha.drop (by omega : 2*j+2 ≤ 2*j+2+1)) hh
    have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ ((j:ℝ)+2)*p by positivity)
    have hw := (H.walk_bounds m ha hh).2
    rw [show 2*j+2+1=2*j+1+2 by omega,expand_two,Nat.cast_succ]
    linarith only [hm,hw,mul_le_mul_of_nonneg_left ht m.hz]

end Patterns.Weighted.AxisFlow
