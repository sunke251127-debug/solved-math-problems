import Patterns.LocalPieces
import Patterns.LocalTrace
import Patterns.ContactMinimal

/-!
# A finite list containing every return

A length table on [0,U] gives an explicit list of candidate weights.
Every actual return is witnessed by a contact in the very same
table, even if the return is the right endpoint of the window.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def cuts (P K N : ℕ) := {t : ℝ | 0 ≤ t ∧ boundedContact P K N t}

variable {P K N : ℕ} {U t : ℝ}

theorem cuts_finite (hp : 1 ≤ P) (hk : 1 ≤ K) (N : ℕ) : (cuts P K N).Finite :=
  bounded_finite hp hk N

theorem cuts_algebraic (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : t ∈ cuts P K N) :
    IsAlgebraic ℚ t ∧ 1 < t := by
  obtain ⟨ha,c,_,hc⟩ := ht
  exact ⟨hc.algebraic hp hk ha,hc.above_one hp hk ha⟩

theorem cuts_degree (hp : 2 ≤ P) (hk : 1 ≤ K) (ht : t ∈ cuts P K N) :
    (minpoly ℚ t).natDegree < N := by
  obtain ⟨ha,c,hn,hc⟩ := ht
  exact (hc.length_degree (by omega) hk ha (hp.trans hc.1.1)).trans_le hn

theorem Table.return_crossing (h : Table P K N (Icc 0 U)) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : t ∈ returns (valid P K)) (hu : t ≤ U) :
    ∃ c ∈ box P K N, Crossing P K .left t c := by
  obtain ⟨hv,a,ha,hl,hg⟩ := ht
  have ht' := ha.trans_lt hl
  have hh : ∃ᶠ z in 𝓝[<] t, ∃ c ∈ box P K N, fails P K c z := by
    apply Eventually.frequently
    filter_upwards [left_cap hp hk ht' hv,Ioo_mem_nhdsLT hl] with z hz he
    have hm := h.finite hp hk z ⟨hz.1,he.2.le.trans hu⟩
    by_contra! hx
    exact hg he (hm.mpr ⟨hz,hx⟩)
  obtain ⟨c,hc,hf⟩ := (frequently_exists_finite (box_finite P K N)).mp hh
  have he : ∃ᶠ z in Side.left.near t, fails P K c z := hf
  exact ⟨c,hc,contact_of_side hp hk ht' hv he,Side.stabilize (fails_pieces P K c) ht' he⟩

theorem Table.return_mem (h : Table P K N (Icc 0 U)) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : t ∈ returns (valid P K)) (hu : t ≤ U) : t ∈ cuts P K N := by
  obtain ⟨c,hc,he⟩ := h.return_crossing hp hk ht hu
  exact ⟨ht.1.1,c,hc.2.1,he.1⟩

theorem clipped_returns (S : Set ℝ) (U : ℝ) : returns (S ∩ Icc 0 U) = returns S ∩ Icc 0 U := by
  ext x
  constructor
  · rintro ⟨⟨hs,hx⟩,a,ha,hl,hg⟩
    exact ⟨⟨hs,a,ha,hl,fun _ hz hh =>
      hg hz ⟨hh,ha.trans hz.1.le,hz.2.le.trans hx.2⟩⟩,hx⟩
  rintro ⟨⟨hs,a,ha,hl,hg⟩,hx⟩
  exact ⟨⟨hs,hx⟩,a,ha,hl,fun _ hz hh => hg hz hh.1⟩

theorem Table.clipped (h : Table P K N (Icc 0 U)) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    returns (valid P K ∩ Icc 0 U) ⊆ cuts P K N := by
  rw [clipped_returns]
  exact fun _ ht => h.return_mem hp hk ht.1 ht.2.2

theorem DetectsBoth.finite_returns (h : DetectsBoth P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (U : ℝ) : (returns (valid P K) ∩ Icc 0 U).Finite := by
  obtain ⟨N,hN⟩ := h.compact hp hk (isCompact_Icc (a:=0) (b:=U))
  exact (cuts_finite hp hk N).subset fun _ ht => hN.return_mem hp hk ht.1 ht.2.2

end Patterns.Weighted.LocalAxis
