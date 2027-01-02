import Patterns.SmallSignHighest
import Patterns.SmallSignFailure

/-!
# A positive zero without a sign assumption below the leading degree

For a supported center with a negative leading coefficient,
the determinant is eventually negative and starts positive.
This part needs no sign information in the middle. The same
argument applies to a negative coefficient at any actual top.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open Axis DimerSign Finset Filter Topology

variable {n : ℕ} {c : Center}

theorem eventually_negative (hn : n ≤ R c) (ht : det c n < 0)
    (ho : ∀ i : ℕ, n < i → det c i = 0) :
    ∀ᶠ z : ℝ in atTop, wordDet c z < 0 := by
  have h := (reverse_limit n (det c)).eventually_lt_const ht
  filter_upwards [eventually_gt_atTop (0:ℝ),h] with z hz he
  rw [wordDet,polynomial c hz.le,← cutoff_eq z _ hn ho,reverse_eval _ _ hz]
  exact mul_neg_of_pos_of_neg (pow_pos hz _) he

theorem sign_root (hc : 0 < c.row 0 c.k) (hn : n ≤ R c) (ht : det c n < 0)
    (ho : ∀ i : ℕ, n < i → det c i = 0) :
    ∃ z : ℝ, 0 < z ∧ wordDet c z=0 := by
  obtain ⟨z,hz,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_negative hn ht ho)).exists
  have h₀ := word_zero hc
  rw [wordDet,polynomial c le_rfl] at h₀
  rw [wordDet,polynomial c hz.le] at he
  have hd : Continuous (evaluate (R c) (det c)) := by
    unfold evaluate
    exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_id.pow i)
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' hz.le hd.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨he.le,h₀.le⟩)
  refine ⟨x,hx.1.lt_of_ne ?_,?_⟩
  · intro h'
    rw [← h'] at h
    exact h₀.ne' h
  rw [wordDet,polynomial c hx.1,h]

theorem active_root (hp : 2 ≤ c.p) (hc : 0 < c.row 0 c.k) (h : Active c) :
    ∃ z : ℝ, 0 < z ∧ wordDet c z=0 := by
  apply sign_root hc (le_refl (R c)) ((high_iff hp).mpr h)
  intro i hi
  have hk := c.hk
  have hm (k : ℕ) : Supported (entryAt c k) ((k+Joint.rowShift c)/2) :=
    entries (nominal c (by omega))
  unfold R at hi
  rw [det,after_product (t:=(i:ℤ)) (hm c.k) (hm c.k) (by omega),
    after_product (t:=(i:ℤ)) (hm (c.k-1)) (hm (c.k+1)) (by omega),sub_zero]

theorem word_support {k i : ℕ} (hp : 2 ≤ c.p) (h : 0 < Space.coeff c k i) :
    0 < c.row 0 k := by
  have hn := ((Space.coeff_iff c hp k i).mp h).2
  apply (c.support_fixed le_rfl hp k).mpr
  cases hb : c.base <;> cases hs : c.start <;>
    simp [hb,hs,Joint.rowShift,Joint.degreeShift] at hn ⊢ <;> omega

theorem lower_odd_root {m : ℕ} (hp : 5 ≤ c.p) (hr : 2*m+3 ≤ R c)
    (hn : c.n = c.k+Joint.degreeShift c+R c+(c.p-2)*m+(c.p-3)) :
    ∃ z : ℝ, 0 < z ∧ wordDet c z=0 := by
  obtain ⟨ht,hc,hg,ho⟩ := negative hp hr hn
  apply sign_root (word_support (by omega) hc.pos) ht.le
  · push_cast
    exact hg
  intro i hi
  exact ho _ (by omega)

end Patterns.Weighted.SmallSign
