import Patterns.SpaceSum
import Patterns.SpaceEdge

/-!
# Turning a coefficient into a limit at large weights

If the coefficients above a chosen degree are zero, divide the
finite sum by that power of z. The limit may itself be zero.
No assertion about the degree of a zero polynomial is needed.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Finset Axis Joint Filter Topology

variable {p s n r a b i m : ℕ}

theorem series_limit (p b s n r a m : ℕ) :
    Tendsto (fun z : ℝ => series p b s n r a m z / z^m) atTop (𝓝 (term p b s n r m a)) := by
  induction m with
  | zero => simpa [series] using
      (tendsto_const_nhds (x:=term p b s n r 0 a) (f:=(atTop : Filter ℝ)))
  | succ m ih =>
    have ht : Tendsto (fun z : ℝ => z) atTop atTop := tendsto_id
    have hh := (ih.div_atTop ht).add
      (tendsto_const_nhds (x:=term p b s n r (m+1) a))
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    change series p b s n r a m z / z^m / z + _ = series p b s n r a (m+1) z / _
    rw [series,series,sum_range_succ _ (m+1),pow_succ]
    field_simp <;> ring

theorem truncate (h : ∀ i : ℕ, m < i → term p b s n r i a = 0)
    {M : ℕ} (hm : m ≤ M) (z : ℝ) :
    series p b s n r a m z = series p b s n r a M z := by
  unfold series
  apply sum_subset (range_mono (Nat.add_le_add_right hm 1))
  intro i hi h'
  rw [h i (by have := not_lt.mp (mt mem_range.mpr h'); omega),mul_zero]

def coeff (c : Center) (k i : ℕ) :=
  term c.p (boundary c) (k+degreeShift c) c.n (k+rowShift c) i (offset c)

def atMost (c : Center) (k m : ℕ) := ∀ i : ℕ, m < i → coeff c k i = 0

theorem row_limit (c : Center) (k : ℕ) (h : atMost c k m) :
    Tendsto (fun z : ℝ => c.row z k / z^m) atTop (𝓝 (coeff c k m)) := by
  let M := max m ((k+rowShift c)/2)
  apply (series_limit c.p (boundary c) (k+degreeShift c) c.n
    (k+rowShift c) (offset c) m).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  rw [truncate (p:=c.p) (b:=boundary c) (s:=k+degreeShift c) (n:=c.n)
    (r:=k+rowShift c) (a:=offset c) h (show m ≤ M from le_max_left _ _),
    literal c hz k M (le_max_right _ _)]

theorem boundary_le (c : Center) : boundary c ≤ 1 := by
  unfold boundary
  split <;> omega

theorem coeff_iff (c : Center) (hp : 2 ≤ c.p) (k i : ℕ) :
    0 < coeff c k i ↔ 2*i ≤ k+rowShift c ∧
      k+degreeShift c+(k+rowShift c)+(c.p-2)*i+
        (if 2*i=k+rowShift c then boundary c else 0) ≤ c.n :=
  support hp (boundary_le c)

theorem degree_le (c : Center) (hp : 2 ≤ c.p) (k m : ℕ)
    (h : ∀ i : ℕ, m < i → 2*i ≤ k+rowShift c →
      c.n < k+degreeShift c+(k+rowShift c)+(c.p-2)*i+
        (if 2*i=k+rowShift c then boundary c else 0)) : atMost c k m := by
  intro i hi
  refine le_antisymm ?_ (term_nn _ _ _ _ _ _ _)
  exact not_lt.mp fun he =>
    let hh := (coeff_iff c hp k i).mp he
    (h i hi hh.1).not_ge hh.2

end Patterns.Weighted.Space
