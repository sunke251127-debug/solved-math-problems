import Patterns.TurningSeparation
import Patterns.TurningLiteral

/-!
# Long words on the left of a valid critical weight

Even if the second correction vanishes, the first coefficient has
strictly negative weight slope. Compare each long word to itself
at the root. This gives a uniform strict inequality on the left
without any assumption on the rate of approach at the root.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Turning Joint Axis Filter Topology Set

variable {P K : ℕ} {c : Center} {t a : ℝ}

theorem strict_test (h : Rate (quotient c) t a) :
    ∀ᶠ x in around t, x.1 < t →
      limitTest c (t, invN x.2) < limitTest c (x.1, invN x.2) := by
  have hg : Regular t (limitTest c) := regular_test _ h.den (regular_one _ h.den)
  obtain ⟨r,s,hr,_,he⟩ := hg.variation
  have hz : limitTest c (origin t) = 0 := by simp [limitTest,test,origin,h.zero]
  have h₁ : Tendsto (fun z => limitTest c (z,0) / (z-t)) (𝓝[>] t) (𝓝 (-a)) := by
    simpa only [limitTest,test,zero_mul,add_zero] using h.slope
  have ha := tendsto_nhds_unique (weight_slope hz hr he) h₁
  have hneg : r (diagonal t) < 0 := ha.trans_lt (neg_neg_of_pos h.pos)
  let p (x : ℝ × ℕ) : Pair := ((x.1,invN x.2),(t,invN x.2))
  have hp : Tendsto p (around t) (𝓝 (diagonal t)) :=
    (tendsto_pair t).prodMk_nhds ((approach t).comp tendsto_snd)
  filter_upwards [hp.eventually he,hp.eventually (hr.eventually (gt_mem_nhds hneg))]
    with x hx hx' hl
  change limitTest c (x.1,invN x.2) - limitTest c (t,invN x.2) =
    (x.1-t)*r (p x) + (invN x.2 - invN x.2)*s (p x) at hx
  apply sub_pos.mp
  rw [hx,sub_self,zero_mul,add_zero]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) hx'

/-- At one weight, every supported length in a single column passes. -/
def ColumnPass (P K : ℕ) (c : Center) (t : ℝ) :=
  ∀ n : ℕ, 1 ≤ n → 0 < counts c t n c.k → reference P K t ≤ trial c t n

theorem column_pass (hp : 1 ≤ P) (hk : 1 ≤ K) (hv : t ∈ valid P K)
    (hc : c.fits P K) : ColumnPass P K c t :=
  fun n hn hi => (valid_iff hp hk hv.1).mp hv (resize c n hn) hc hi

theorem root_test_of_column (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hv : ColumnPass P K c t)
    (hc : Target P K c) :
    ∀ᶠ n in atTop, 0 ≤ limitTest c (t, invN n) := by
  obtain ⟨N,hN⟩ := Joint.rectangle (p:=Identities c) (identities c ht)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hm
  have hi := hN.self_of_nhds n hn
  have hg : reference P K t ≤ trial c t n :=
    hv n hm hi.support
  have hl := hi.limit
  rw [hc.right ht he le_rfl] at hl
  exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hg).trans_eq hl) (invN_pos hm)

theorem root_test (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hv : t ∈ valid P K)
    (hc : Target P K c) :
    ∀ᶠ n in atTop, 0 ≤ limitTest c (t, invN n) :=
  root_test_of_column ht he (column_pass hp hk hv hc.fits) hc

theorem strict_root_of_column (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hv : ColumnPass P K c t)
    (hc : Target P K c) :
    ∀ᶠ x in around t, x.1 < t → reference P K x.1 < trial c x.1 x.2 := by
  obtain ⟨a,ha⟩ := hc.rate ht he
  filter_upwards [strict_test ha,tendsto_snd.eventually (root_test_of_column ht he hv hc),
    identities c ht,tendsto_fst.eventually (lt_mem_nhds ht),
    tendsto_snd.eventually (eventually_gt_atTop 0)] with x hx hs hi hz hn hl
  have hn' := mul_pos (invN_pos hn) (hs.trans_lt (hx hl))
  exact (reference_le hp hk hz.le c hc.fits).trans_lt (sub_pos.mp (hi.limit.symm ▸ hn'))

theorem strict_root (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hv : t ∈ valid P K)
    (hc : Target P K c) :
    ∀ᶠ x in around t, x.1 < t → reference P K x.1 < trial c x.1 x.2 :=
  strict_root_of_column hp hk ht he (column_pass hp hk hv hc.fits) hc

end Patterns.Weighted.LocalAxis
