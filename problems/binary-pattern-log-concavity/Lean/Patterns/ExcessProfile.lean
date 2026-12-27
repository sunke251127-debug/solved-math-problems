import Patterns.ExcessBoundary
import Patterns.ExcessAtom

/-!
# Convergence to the two Hermite profiles

The three indices of the central and neighboring rows differ
by bounded amounts. At a finite limiting parameter a, the
ordinary row tends to E_m(a). The boundary row tends to
E_{m-1}(a) + 2a E_m(a), including the case of zero excess.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology Hermite Finset

variable {k r s : ℕ → ℕ} {x : ℕ → ℝ} {a : ℝ}

theorem value_true (a : ℝ) (m : ℕ) :
    value true a m =
      (if m=0 then 0 else value false a (m-1)) + 2*a*value false a m := by
  cases m with
  | zero =>
    simp [value,B,deriv_zero]
    ring
  | succ m => rw [value_step,if_neg (by omega),Nat.add_sub_cancel]

theorem front_limit (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop (𝓝 a)) (m : ℕ) :
    Tendsto (fun i => front (k i:ℝ)⁻¹ (x i) (r i) (s i) m)
      atTop (𝓝 (if m=0 then 0 else value false a (m-1))) := by
  by_cases hh : m=0
  · simp only [front,if_pos hh]
    exact tendsto_const_nhds
  simp only [front,if_neg hh]
  exact normal_limit hk hr hs hx _

theorem profile_limit (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop (𝓝 a)) (e : Bool) (m : ℕ) :
    Tendsto (fun i => profile e (k i:ℝ)⁻¹ (x i) (r i) (s i) m)
      atTop (𝓝 (value e a m)) := by
  cases e
  · exact normal_limit hk hr hs hx m
  rw [value_true]
  exact (front_limit hk hr hs hx m).add (((tendsto_const_nhds (x:=(2:ℝ))).mul hx).mul
    (normal_limit hk (hr.sub 1) hs hx m))

theorem plain_pos (ha : 0 < a) (m : ℕ) : 0 < value false a m := by
  rw [value_eq]
  apply sum_pos'
  · intro i _
    exact mul_nonneg (mul_pos (unit_pos _) (unit_pos _)).le (pow_pos ha _).le
  exact ⟨m,singles_iff.mpr ⟨le_rfl,by omega⟩,
    mul_pos (mul_pos (unit_pos _) (unit_pos _)) (pow_pos ha _)⟩

theorem value_pos (ha : 0 < a) (e : Bool) (m : ℕ) : 0 < value e a m := by
  cases e
  · exact plain_pos ha _
  rw [value_true]
  refine add_pos_of_nonneg_of_pos ?_ (mul_pos (mul_pos (by norm_num) ha) (plain_pos ha m))
  split
  · exact le_refl _
  exact (plain_pos ha _).le

end Patterns.Weighted.Excess
