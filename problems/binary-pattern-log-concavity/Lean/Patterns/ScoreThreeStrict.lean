import Patterns.ScoreThreeEdge
import Patterns.ScoreThreeCoverFirst
import Patterns.ScoreThreeCoverLast

/-!
# The full third score through the first-order cap

Each case uses the literal word length before subtracting its
offset. The result is strict for all finite words, including at a
zero of the first correction.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open Axis FiniteAxis

variable {P K : ℕ} {z : ℝ} {c : Center} {Z : ℝ} (w : Family Z)

/-- These are the only columns requiring a first-order cap. -/
def exceptional (P p : ℕ) (base start : Bool) : Prop :=
  p = P ∧ ((p = 1 ∧ base = false ∧ start = false) ∨
    (p ≤ 2 ∧ base = true ∧ start = true))

theorem all_directions (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : P ≤ w.a+w.b) (hr : K ≤ 3)
    (hc : exceptional P (w.a+w.b) w.base w.start → 0 ≤ firstCoeff P (firstOddAtLeast K) w.z)
    (n : ℕ) (hn : w.a+w.b+2 ≤ n) (hm : least w.base w.start (w.a+w.b) ≤ n)
    (hi : 0 < w.words n 3) : reference P K w.z < w.gap false n 3 := by
  cases hb : w.base <;> cases hu : w.start
  · by_cases he : w.a+w.b = 1
    · apply edge_III_one w hp hk (by omega) hr
        (hc ⟨by omega,Or.inl ⟨he,hb,hu⟩⟩) he hb hu n _ hi
      simpa [least,hb,hu,he] using hm
    apply third_gap w hp hk hl hr n hi
    rw [formula_III w _ n (by omega) hb hu]
    exact regularIII (by omega) hn (by simpa [least,hb,he] using hm) w.hz
  · apply third_gap w hp hk hl hr n hi
    rw [formula_II w _ n (by omega) hb hu]
    by_cases he : w.a+w.b = 1
    · simp only [he]
      have hm' : 7 ≤ n := by simpa [least,hb,hu,he] using hm
      convert II_one (x:=(n-7:ℕ)) (by positivity) w.hz using 2 <;> norm_cast <;> omega
    have hm' : 8 ≤ n := by simpa [least,hb,he] using hm
    exact regularII (by omega) (by omega) (by omega) w.hz
  · apply third_gap w hp hk hl hr n hi
    rw [formula_I w _ n (by omega) hb hu]
    by_cases he : w.a+w.b = 1
    · simp only [he]
      have hm' : 7 ≤ n := by simpa [least,hb,hu,he] using hm
      convert I_one (x:=(n-7:ℕ)) (by positivity) w.hz using 2 <;> norm_cast <;> omega
    have hm' : 9 ≤ n := by simpa [least,hb,he] using hm
    exact regularI (by omega) (by omega) (by omega) w.hz
  by_cases he : w.a+w.b = 1
  · apply edge_IV_one w hp hk (by omega) hr
      (hc ⟨by omega,Or.inr ⟨by omega,hb,hu⟩⟩) he hb hu n _ hi
    simpa [least,hb,he] using hm
  have hm' : 9 ≤ n := by simpa [least,hb,he] using hm
  by_cases ht : w.a+w.b = 2
  · exact edge_IV_two w hp hk (by omega) hr
      (fun h => hc ⟨by omega,Or.inr ⟨ht.le,hb,hu⟩⟩) ht hb hu n hm' hi
  apply third_gap w hp hk hl hr n hi
  rw [formula_IV w _ n (by omega) hb hu]
  exact regularIV (by omega) hn hm' w.hz

theorem away (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (ht : exceptional P c.p c.base c.start → 0 ≤ firstCoeff P (firstOddAtLeast K) z)
    (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (he : c.k = 3) : reference P K z < c.gap z := by
  by_contra! hh
  have hn := Joint.visible c hp hk hc hi hh
  have hu := upper_row hz hh
  rw [he] at hi hu
  have hg := all_directions (c.atWeight z hz) hp hk hc.1 (hc.2.trans he.le) ht c.n hn
    (length_le hz hu) hi
  have h₁ : (c.atWeight z hz).gap false c.n 3 = c.gap z := by
    unfold Center.gap
    rw [he]
    rfl
  rw [h₁] at hg
  exact hh.not_gt hg

theorem strict (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∈ cap P K) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (he : c.k = 3) : reference P K z < c.gap z :=
  away hp hk hz.1 (fun _ => hz.2) hc hi he

theorem forced (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hc : c.fits P K)
    (hi : 0 < c.row z c.k) (he : c.k = 3) (h : c.gap z ≤ reference P K z) :
    exceptional P c.p c.base c.start ∧ 1 < z ∧ (K = 2 ∨ K = 3) ∧
      firstCoeff P (firstOddAtLeast K) z < 0 := by
  have hu : 1 < z := lt_of_not_ge fun hv => h.not_gt (unit_strict hp hk ⟨hz,hv⟩ c hc hi)
  have hn : ¬(exceptional P c.p c.base c.start → 0 ≤ firstCoeff P (firstOddAtLeast K) z) :=
    fun hc' => h.not_gt (away hp hk hz hc' hc hi he)
  push Not at hn
  have ht := hc.2
  have h₁ : K ≠ 1 := by
    intro ha
    subst K
    exact hn.2.not_ge (coeff_pos_of_le hp (by decide) (show firstOddAtLeast 1 ≤ P from hp) hz).le
  exact ⟨hn.1,hu,by omega,hn.2⟩

end Patterns.Weighted.ScoreThree
