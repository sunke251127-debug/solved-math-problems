import Patterns.AxisBandEdge

/-!
# Entering and leaving a closed score band

At a return the first-order cap still holds on the left.
At a departure we require a later pass. This supplies the cap
on the right, even if the first-order root is finite.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis LongPattern LastShift CriticalOrder Filter Set Topology

variable {P K J N : ℕ} {s : Side} {a b t z : ℝ} {c : Center}

theorem enter (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ha : 0 ≤ a) (hx : a ∉ LongPattern.window P K J) (hab : a < b)
    (hb : b ∈ LongPattern.window P K J) :
    ∃ t c, a < t ∧ t ≤ b ∧ Edge P K J .left t c := by
  obtain ⟨t,⟨hv,x,_,hx',hg⟩,hl,hu⟩ := return_of_gap (closed hp hk hj) ha hx hab hb
  have ht := ha.trans_lt hl
  have he := window_cap hp hk hj hv
  have hf : ∀ᶠ z in 𝓝[<] t, z ∈ cap P K ∧ z ∉ LongPattern.window P K J := by
    filter_upwards [Ioo_mem_nhdsLT ht,Ioo_mem_nhdsLT hx'] with z hz hz'
    exact ⟨⟨hz.1.le,he.2.trans
      (((coeff_strict hp (firstOddAtLeast_pos K hk)) hz.1.le ht.le hz.2).le)⟩,hg hz'⟩
  obtain ⟨c,hc⟩ := minimizing (s:=.left) hp hk hj ht hv hf
  exact ⟨t,c,hl,hu,hc⟩

theorem leave (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ha : 0 < a) (hv : a ∈ LongPattern.window P K J) (hab : a < b)
    (hx : b ∉ LongPattern.window P K J) (hb : b ∈ cap P K) :
    ∃ t c, a ≤ t ∧ t < b ∧ Edge P K J .right t c ∧
      Ioo t b ⊆ (LongPattern.window P K J)ᶜ := by
  obtain ⟨t,ht,hl,hu,hg⟩ := last_pass (closed hp hk hj) hv hab hx
  have hp' := ha.trans_le hl
  have hf : ∀ᶠ z in 𝓝[>] t, z ∈ cap P K ∧ z ∉ LongPattern.window P K J := by
    filter_upwards [Ioo_mem_nhdsGT hu] with z hz
    have hz' := hp'.trans hz.1
    exact ⟨⟨hz'.le,hb.2.trans
      (((coeff_strict hp (firstOddAtLeast_pos K hk)) hz'.le hb.1 hz.2).le)⟩,hg hz⟩
  obtain ⟨c,hc⟩ := minimizing (s:=.right) hp hk hj hp' ht hf
  exact ⟨t,c,hl,hu,hc,hg⟩

theorem Edge.left_failure (h : Edge P K J .left t c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    ∃ z, 0 ≤ z ∧ z < t ∧ z ∉ valid P K := by
  have ht := zero_lt_one.trans (h.arithmetic hp hk).2
  have hf : ∀ᶠ z in 𝓝[<] t, fails P K c z := h.2.2.2.1.2
  obtain ⟨z,hz,hl,hu⟩ := (hf.and (Ioo_mem_nhdsLT ht : ∀ᶠ z in 𝓝[<] t, z ∈ Ioo 0 t)).exists
  exact ⟨z,hl.le,hu,LocalAxis.invalid hp hk hz⟩

theorem Edge.right_failure (h : Edge P K J .right t c) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hb : t < b) : ∃ z, t < z ∧ z < b ∧ z ∉ valid P K := by
  have hf : ∀ᶠ z in 𝓝[>] t, fails P K c z := h.2.2.2.1.2
  obtain ⟨z,hz,hl,hu⟩ := (hf.and (Ioo_mem_nhdsGT hb : ∀ᶠ z in 𝓝[>] t, z ∈ Ioo t b)).exists
  exact ⟨z,hl,hu,LocalAxis.invalid hp hk hz⟩

end Patterns.Weighted.AxisBand
