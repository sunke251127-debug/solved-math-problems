import Patterns.SecondWords

/-!
# The quadratic correction for the original scaled gap

No orientation, score parity, shift or activity restriction enters
the formulas. All parameters except the word length are fixed.
The square of the first correction drops out at a critical root.
-/

noncomputable section
namespace Patterns.Weighted.Second
open Eventual Filter Topology Asymptotics

variable {Z : ℝ} (w : Family Z)

def coefficient (k : ℕ) := correction w k - bend w k ^ 2 / 2

theorem gap_expansion (k : ℕ) (hk : 1 ≤ k) :
    let g := column w.model (w.correction false) k
    let M := (k:ℝ)+1-g
    Expands (fun n => w.gap false n k) g (-(M*bend w k)) (M*coefficient w k) := by
  let g := column w.model (w.correction false) k
  let M := (k:ℝ)+1-g
  have h := (Expands.const (g+M)).add ((neighbors w k).smul (-M))
  rw [show g+M + -M*1 = g by ring,
      show 0 + -M*bend w k = -(M*bend w k) by ring,
      show 0 + -M*(bend w k^2/2 - correction w k) = M*coefficient w k by
        unfold coefficient; ring] at h
  apply h.congr
  filter_upwards [eventually_ge_atTop 1,w.supported_eventually k] with n hn hi
  have he : w.gap false n k - g = M*(1-ratio w k n) := gap_scaled w k n hk hn hi
  linarith only [he]

theorem gap_second (k : ℕ) (hk : 1 ≤ k) :
    let g := column w.model (w.correction false) k
    let M := (k:ℝ)+1-g
    Tendsto (fun n : ℕ => (n:ℝ)*(n*(w.gap false n k-g)-M*bend w k)) atTop
      (𝓝 (M*coefficient w k)) := by
  simpa only [sub_eq_add_neg] using (gap_expansion w k hk).second

theorem gap_error (k : ℕ) (hk : 1 ≤ k) :
    let g := column w.model (w.correction false) k
    let M := (k:ℝ)+1-g
    (fun n : ℕ => w.gap false n k - g - M*bend w k/n - M*coefficient w k/n^2)
      =O[atTop] (fun n : ℕ => 1/(n:ℝ)^3) := by
  simpa only [neg_div,sub_eq_add_neg] using (gap_expansion w k hk).error

theorem zero_bend (k : ℕ) (hk : 1 ≤ k) (he : bend w k = 0) :
    let g := column w.model (w.correction false) k
    Tendsto (fun n : ℕ => (n:ℝ)^2*(w.gap false n k-g)) atTop
      (𝓝 (((k:ℝ)+1-g)*correction w k)) := by
  simpa only [coefficient,he,mul_zero,sub_zero,sq,zero_mul,zero_div,mul_assoc]
    using gap_second w k hk

end Patterns.Weighted.Second
