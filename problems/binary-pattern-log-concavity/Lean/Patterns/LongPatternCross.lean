import Patterns.LongPatternWords
import Patterns.LongPatternTransfer

/-!
# A cross inequality for arbitrary activity and long patterns

The zero-activity proof supplies the spare finite factor
(u−1)/u. Here u is the total length parameter minus the degree,
always between 1 and n on the support of the center.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

variable {Z : ℝ} (w : Family Z) {n k : ℕ}

theorem normalize {s u a b c x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (s+1)*u*y^2*a*c ≤ s*(u-1)*(x*z)*b^2) :
    (s+1)*u*(a/x)*(c/z) ≤ s*(u-1)*(b/y)^2 := by
  field_simp
  linarith only [h]

theorem avoid_bound (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : 0 < (avoid w).words n k) :
    let u := ((avoid w).total n:ℝ)-((k:ℝ)+w.model.degreeShift)
    let s := (k:ℝ)+w.model.degreeShift
    1 ≤ u ∧ u ≤ n ∧ (s+1)*u*value (avoid w) n (k-1)*value (avoid w) n (k+1)
      ≤ s*(u-1)*value (avoid w) n k^2 := by
  obtain ⟨hu,hc⟩ := (avoid w).avoid_cross rfl n k hn hk hb
  change k+w.model.degreeShift < (avoid w).total n at hu
  have hl : (k:ℝ)+w.model.degreeShift+1 ≤ (avoid w).total n := by exact_mod_cast hu
  have hh : ((avoid w).total n:ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast (show (avoid w).total n ≤ n+1 by unfold Family.total; omega)
  have hs : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by linarith only [hl],by linarith only [hh,hs,Nat.cast_nonneg (α:=ℝ) w.model.degreeShift],?_⟩
  simp only [Nat.cast_add] at hc
  unfold value
  exact normalize (mass_pos _ _) (mass_pos _ _) (mass_pos _ _) hc

theorem cross (hp : 5 ≤ w.a+w.b)
    (h : 32*((k:ℝ)+3)^2*w.z ≤ ((w.a+w.b:ℕ):ℝ))
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : 0 < w.words n k) :
    let s := (k:ℝ)+w.model.degreeShift
    (s+1)*value w n (k-1)*value w n (k+1)
      ≤ s*(1-retained k/n)*value w n k^2 := by
  obtain ⟨hu,hun,hc⟩ := avoid_bound w hn hk (supported w hp h hn hb)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  exact transfer hn' hu hun (by positivity) (radius_nonnegative k) (retained_pos k).le
    (radius_eq k).le (words_ratio w hp h hn (by omega : k-1 ≤ k+1))
    (words_ratio w hp h hn (Nat.le_succ k)) (words_ratio w hp h hn le_rfl)
    (avoid_nonnegative w hn _) (avoid_nonnegative w hn _) (avoid_nonnegative w hn _) hc

end Patterns.Weighted.LongPattern
