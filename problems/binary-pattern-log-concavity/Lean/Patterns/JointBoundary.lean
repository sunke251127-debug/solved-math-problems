import Patterns.JointLocal
import Patterns.JointRoot
import Patterns.JointCells

/-!
# Locating finite positive boundaries of validity

Local detection by finitely many columns is a separate hypothesis.
All lengths in these columns are initially allowed. The uniform tail
then reduces a boundary away from the first-order root to a bounded
length, yielding a finite equality and an algebraic weight.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Filter Topology

def resize (c : Center) (n : ℕ) (hn : 1 ≤ n) : Center :=
  {c with n:=n, hn:=hn}

def detects (P K : ℕ) (s : Set Center) (z : ℝ) : Prop :=
  z ∉ valid P K → ∃ c ∈ s, ∃ n : ℕ, 1 ≤ n ∧
    0 < counts c z n c.k ∧ trial c z n < reference P K z

def LocalDetection (P K : ℕ) (t : ℝ) : Prop :=
  ∃ s : Set Center, s.Finite ∧ (∀ c ∈ s, c.fits P K) ∧
    ∀ᶠ z in 𝓝 t, detects P K s z

variable {P K N : ℕ} {t : ℝ}

theorem local_test (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t)
    (hd : 0 < firstCoeff P (firstOddAtLeast K) t) (hl : LocalDetection P K t) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝 t, z ∈ valid P K ↔ ¬boundedFailure P K N z := by
  obtain ⟨s,hs,hf,he⟩ := hl
  obtain ⟨N,hN⟩ := uniform_strict hp hk ht hd hs hf
  refine ⟨N,?_⟩
  filter_upwards [he,hN,lt_mem_nhds (zero_lt_one.trans_le ht)] with z hz h hz'
  constructor
  · rintro hv ⟨c,_,hc,hi,hg⟩
    exact hg.not_ge ((valid_iff hp hk hz'.le).mp hv c hc hi)
  intro hv
  by_contra hx
  obtain ⟨c,hc,n,hn,hi,hg⟩ := hz hx
  have hu : n < N := lt_of_not_ge fun h' => hg.asymm (h n h' c hc).2
  exact hv ⟨resize c n hn,hu.le,hf c hc,hi,hg⟩

theorem contact_near (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) (hf : ∃ᶠ z in 𝓝 t, boundedFailure P K N z) :
    ∃ c ∈ box P K N, contact P K c t ∧ ∃ᶠ z in 𝓝 t, fails P K c z := by
  have hh : ∃ c ∈ box P K N, ∃ᶠ z in 𝓝 t, fails P K c z := by
    by_contra h
    have hn : ∀ᶠ z in 𝓝 t, ∀ d ∈ box P K N, ¬fails P K d z := by
      apply (eventually_all_finite (box_finite P K N)).mpr
      intro d hd
      by_contra he
      exact h ⟨d,hd,he⟩
    obtain ⟨z,⟨c,hc,hz⟩,h'⟩ := (hf.and_eventually hn).exists
    exact (safe_box hp hk h' c hz).not_ge hc
  obtain ⟨c,hc,h⟩ := hh
  obtain ⟨z,hz,hz'⟩ := (h.and_eventually (lt_mem_nhds ht)).exists
  have hi := (c.row_transfer c.k hz'.le ht).2 hz.2.1
  have hg := (valid_iff hp hk ht.le).mp hv c hc.1 hi
  refine ⟨c,hc,⟨hc.1,hi,(hg.eq_of_not_lt ?_).symm⟩,h⟩
  intro hlt
  have he := (reference_continuousAt P K ht.le).eventually_lt (c.gap_continuousAt hi) hlt
  obtain ⟨y,hy,hy'⟩ := (h.and_eventually he).exists
  exact hy.2.2.asymm hy'

theorem boundary_witness (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) (hf : ∃ᶠ z in 𝓝 t, z ∉ valid P K)
    (hl : LocalDetection P K t) :
    IsAlgebraic ℚ t ∧
      (firstCoeff P (firstOddAtLeast K) t = 0 ∨
        ∃ c, contact P K c t ∧ ∃ᶠ z in 𝓝 t, fails P K c z) := by
  rcases (valid_nonneg hp hk hv).eq_or_lt with he|hd
  · exact ⟨algebraic hp (firstOddAtLeast_odd K) ht he.symm,.inl he.symm⟩
  have ht' : 1 ≤ t := by
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := (hf.and_eventually (Ioo_mem_nhds ht h)).exists
    exact hz (unit_valid hp hk ⟨hz'.1.le,hz'.2.le⟩)
  obtain ⟨N,hN⟩ := local_test hp hk ht' hd hl
  have h : ∃ᶠ z in 𝓝 t, boundedFailure P K N z := by
    by_contra hc
    exact hf ((hN.and (not_frequently.mp hc)).mono fun _ h' => not_not.mpr (h'.1.mpr h'.2))
  obtain ⟨c,_,hc,h'⟩ := contact_near hp hk ht hv h
  exact ⟨finite_boundary ht hv hp hk N h,.inr ⟨c,hc,h'⟩⟩

end Patterns.Weighted.Joint
