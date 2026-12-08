import Patterns.CutoffOptimal

open Filter
open scoped Topology

namespace Patterns

/-- Away from the first retained odd column, the next odd constant is a
uniform lower bound, leaving a positive separation from the infimum. -/
private theorem next_odd_separation {r n k : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hrk : r ≤ k) (hi : k ≤ (2*n-2)/3) (hne : k ≠ firstOddAtLeast r) :
    oddColumnConstant (firstOddAtLeast r+2) < scaledGap n k := by
  let j := firstOddAtLeast r
  have hj : 1 ≤ j := firstOddAtLeast_pos r hr
  have hjo : j%2=1 := firstOddAtLeast_odd r
  by_cases heven : k%2 = 0
  · exact (oddColumnConstant_lt_one (j+2) (by omega)).trans
      (scaledGap_even_gt_one n k hn (hr.trans hrk) hi heven)
  · have ho : k%2=1 := by omega
    have hjk : j ≤ k := firstOddAtLeast_le_of_odd hrk ho
    have hn' : k ≠ j := hne
    have hstep : j+2 ≤ k := by omega
    have hnext : firstOddAtLeast (j+2) = j+2 := by
      simp [firstOddAtLeast, show (j+2)%2=1 by omega]
    simpa only [cutoffConstant, hnext] using
      wordCount_cutoff_bound (j+2) (by omega) n k hn hstep hi

/-- A sequence of supported pairs approaches the sharp cutoff bound exactly
when its column is eventually the first retained odd column and its lengths
tend to infinity. -/
theorem wordCount_cutoff_extremizing_sequence (r : ℕ) (hr : 1 ≤ r)
    (len col : ℕ → ℕ) (hs : ∀ i, 1 ≤ len i ∧ r ≤ col i ∧ col i ≤ (2*len i-2)/3) :
    Tendsto (fun i => scaledGap (len i) (col i)) atTop (𝓝 (cutoffConstant r)) ↔
      (∀ᶠ i in atTop, col i = firstOddAtLeast r) ∧ Tendsto len atTop atTop := by
  let j := firstOddAtLeast r
  constructor
  · intro hconv
    have hsep : cutoffConstant r < oddColumnConstant (j+2) :=
      oddColumnConstant_step j (firstOddAtLeast_pos r hr)
    have hcol : ∀ᶠ i in atTop, col i = j := by
      filter_upwards [hconv.eventually_lt_const hsep] with i hlt
      by_contra hne
      obtain ⟨hn, hrk, hi⟩ := hs i
      exact hlt.asymm (next_odd_separation hr hn hrk hi hne)
    refine ⟨hcol, tendsto_atTop.2 ?_⟩
    -- An admissible fixed length has a strict gap; an inadmissible length
    -- cannot recur once the column has stabilized.
    have havoid (b : ℕ) : ∀ᶠ i in atTop, len i ≠ b := by
      by_cases hb : 1 ≤ b ∧ j ≤ (2*b-2)/3
      · have hbound := wordCount_cutoff_bound r hr b j hb.1 (le_firstOddAtLeast r) hb.2
        filter_upwards [hcol, hconv.eventually_lt_const hbound] with i hc hlt
        intro heq
        simp only [hc, heq, lt_self_iff_false] at hlt
      · filter_upwards [hcol] with i hc
        intro heq
        obtain ⟨hn, _, hi⟩ := hs i
        exact hb (by simpa only [hc, heq] using And.intro hn hi)
    intro b
    induction b with
    | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
    | succ b ih =>
      filter_upwards [ih, havoid b] with i hge hne
      omega
  · rintro ⟨hc, hlen⟩
    apply ((wordCount_cutoff_tendsto r).comp hlen).congr'
    filter_upwards [hc] with i hi
    simp only [Function.comp_apply, hi]

end Patterns
