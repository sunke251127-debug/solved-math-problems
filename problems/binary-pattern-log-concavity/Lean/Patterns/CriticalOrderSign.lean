import Patterns.CriticalOrderExpansion

/-!
# Signs of both principal coefficients

Passing the reference at a single weight forces a positive leading
coefficient. The slope in the weight is shared by both comparisons.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning Filter Topology

variable {f : Fraction} {t b a : ℝ} {e P K : ℕ} {c : Center} {A B D E : Point → ℝ}

theorem Expansion.slope (h : Expansion f t b e A B D E)
    (hr : Rate f t a) (he : 0 < e) :
    A (origin t) = a ∧ D (origin t) = a := by
  have ht : Tendsto (fun z : ℝ => (z,(0:ℝ))) (𝓝[>] t) (𝓝 (origin t)) :=
    (show Tendsto id (𝓝[>] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have ha : Tendsto (fun z => first f z / (z-t)) (𝓝[>] t) (𝓝 (-A (origin t))) := by
    apply (h.regA.continuous.tendsto.comp ht).neg.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change -A (z,0) = _
    simp only [h.front z,evalTest,zero_pow he.ne',zero_mul,zero_sub]
    have hn := (sub_pos.mpr (show t < z from hz)).ne'
    field_simp
  have hs := neg_injective (tendsto_nhds_unique ha hr.slope)
  exact ⟨hs,h.same.symm.trans hs⟩

theorem Expansion.exact (h : Expansion f t b e A B D E) (hd : atPair t 0 f.bot ≠ 0) :
    ∀ᶠ x in 𝓝 (origin t),
      f.val x.1 x.2 - f.val x.1 0 = x.2 * evalTest t e A B x := by
  filter_upwards [step_local Regular.snd rfl f hd,h.limit] with x hx hy
  rw [hx,hy]

theorem Expansion.length (h : Expansion (quotient c) t b e A B D E)
    (ht : 0 < t) :
    ∀ᶠ n in atTop, trial c t n - (quotient c).val t 0 =
      invN n ^ (e+1) * B (t,invN n) := by
  have ha : Tendsto (fun n => (t,invN n)) atTop (𝓝 (origin t)) :=
    tendsto_const_nhds.prodMk_nhds invN_tendsto
  filter_upwards [ha.eventually (h.exact (quotient_origin c ht.le)),
    (constant_weight t).eventually (supported c ht)] with n hn hi
  change (quotient c).val t (invN n) - (quotient c).val t 0 = _ at hn
  rw [← show (quotient c).val t (invN n) = trial c t n from hi.2,hn]
  simp only [evalTest,sub_self,zero_mul,sub_zero,pow_succ]
  ring

theorem Leading.pos (h : Leading t b e (quotient c)) (hc : Target P K c)
    (ht : 0 < t) (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hv : LocalAxis.ColumnPass P K c t) : 0 < b := by
  obtain ⟨A,B,D,E,hex⟩ := h.expansion (quotient_origin c ht.le)
  have ha : Tendsto (fun n => (t,invN n)) atTop (𝓝 (origin t)) :=
    tendsto_const_nhds.prodMk_nhds invN_tendsto
  have hh := hex.regB.continuous.tendsto.comp ha
  rw [hex.left] at hh
  refine lt_of_le_of_ne (ge_of_tendsto hh ?_) h.ne.symm
  filter_upwards [hex.length ht,(constant_weight t).eventually (supported c ht),
    eventually_gt_atTop 0] with n hn hi hn'
  rw [hc.right ht he le_rfl] at hn
  exact nonneg_of_mul_nonneg_right (hn ▸ sub_nonneg.mpr (hv n hn' hi.1))
    (pow_pos (invN_pos hn') _)

theorem positive_order (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : Target P K c)
    (ht : 0 < t) (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hv : LocalAxis.ColumnPass P K c t) :
    ∃ e b, Leading t b e (quotient c) ∧ 0 < e ∧ e+1 ≤ 2*(c.k+1) ∧ 0 < b ∧
      (e = 1 ↔ second (quotient c) t ≠ 0) := by
  obtain ⟨e,b,hl,hp',hd⟩ := leading hp hk hc ht he hv
  obtain ⟨a,ha⟩ := hc.rate ht he
  exact ⟨e,b,hl,hp',hd,hl.pos hc ht he hv,hl.order_one ha.zero⟩

end Patterns.Weighted.CriticalOrder
