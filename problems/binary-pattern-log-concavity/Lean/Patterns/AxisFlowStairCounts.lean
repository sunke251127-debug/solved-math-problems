import Patterns.AxisFlowStairMean
import Patterns.AxisFlowPositive
import Patterns.AxisFlowDilationLaws

/-!
# Length order for actual word counts

Identify the differentiated dimer sum with the
marked row at an arbitrary length. This transfers
the first-moment comparison to every orientation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand Finset

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem marked_series (c : Center) (hn : 1 ≤ n) (i : ℕ) (hz : 0 < z) :
    z*atLength marked c n i z =
      ∑ j ∈ range ((i+rowShift c)/2+1), (j:ℝ)*(z^j*
        Space.term c.p (boundary c) (i+degreeShift c) n (i+rowShift c) j (boundary c)) := by
  let d := resize c n hn
  change z*atLength marked d d.n i z =
    ∑ j ∈ range ((i+rowShift d)/2+1), (j:ℝ)*(z^j*Space.coeff d i j)
  rw [derivative_eq _ _ hz,row_prime d i hz,mul_sum]
  apply sum_congr rfl
  intro j _
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

theorem count_order (hp : 24 ≤ c.p) (hs : 2 ≤ i+degreeShift c) (hn : 1 ≤ n)
    (hl : n+1 ≤ (i+degreeShift c-1)*c.p) (hz : 0 < z) :
    z*atLength marked c n i z*counts c z (n+1) i ≤
      counts c z n i*(z*atLength marked c (n+1) i z) := by
  have ht : 1 ≤ n+1 := by omega
  rw [marked_series c hn i hz,marked_series c ht i hz]
  let t := (i+rowShift c)/2
  have he (m : ℕ) (hm : 1 ≤ m) :
      counts c z m i = Space.series c.p (boundary c) (i+degreeShift c) m
        (i+rowShift c) (boundary c) t z :=
    (Space.literal (resize c m hm) hz.le i t le_rfl).symm
  rw [he n hn,he (n+1) ht]
  exact term_weighted_order hp (Space.boundary_le c) hs hl _ _ hz.le

theorem mean_length (hp : 24 ≤ c.p) (hs : 2 ≤ i+degreeShift c) (hn : 1 ≤ n)
    (hl : n+1 ≤ (i+degreeShift c-1)*c.p) (hz : 0 < z)
    (h₀ : 0 < counts c z n i) (h₁ : 0 < counts c z (n+1) i) :
    mean (resize c n hn) i z ≤ mean (resize c (n+1) (by omega)) i z := by
  change raw (resize c n hn) i 1 z / counts c z n i ≤
    raw (resize c (n+1) (by omega)) i 1 z / counts c z (n+1) i
  rw [div_le_div_iff₀ h₀ h₁]
  have he := count_order hp hs hn hl hz
  have ht (m : ℕ) (hm : 1 ≤ m) :
      z*atLength marked c m i z = raw (resize c m hm) i 1 z := by
    change z*atLength marked (resize c m hm) (resize c m hm).n i z = _
    rw [derivative_eq _ _ hz,mul_div_cancel₀ _ hz.ne']
  rw [ht n hn,ht (n+1) (by omega),mul_comm (counts _ _ _ _)] at he
  exact he

end Patterns.Weighted.AxisFlow
