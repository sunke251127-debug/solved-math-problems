import Patterns.JointUniform

/-!
# A strict witness excludes all long contenders in a finite list

The witness may come from a completely different orientation, score
or split. The list fixes only the columns, not the lengths. Both
the activity neighborhood and the length bound are common to it.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Filter Topology Set

variable {P K : ℕ} {z : ℝ} {s : Set Center}

theorem reference_le (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (c : Center) (hc : c.fits P K) :
    reference P K z ≤ (quotient c).val z 0 := by
  rw [reference_eq hp hk hz, quotient_limit c hz]
  exact (c.atWeight z hz).envelope_le_column P hp z hz hc.1 le_rfl K c.k hk hc.2

theorem longer_lose (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 < z) (d : Center)
    (hi : 0 < d.row z d.k) (hd : d.gap z < reference P K z)
    (hs : s.Finite) (hf : ∀ c ∈ s, c.fits P K) :
    ∃ N : ℕ, ∀ᶠ t in 𝓝 z, 0 < d.row t d.k ∧ d.gap t < reference P K t ∧
      ∀ n ≥ N, ∀ c ∈ s, 0 < counts c t n c.k ∧ d.gap t < trial c t n := by
  have h : ∀ᶠ x in around z, ∀ c ∈ s,
      0 < counts c x.1 x.2 c.k ∧ d.gap x.1 < trial c x.1 x.2 := by
    apply (eventually_all_finite hs).mpr
    intro c hc
    have h₁ := (quotient c).joint (quotient_origin c hz.le)
    have h₂ : Tendsto (fun x : ℝ × ℕ => d.gap x.1) (around z) (𝓝 (d.gap z)) :=
      (d.gap_continuousAt hi).tendsto.comp tendsto_fst
    have h₃ := hd.trans_le (reference_le hp hk hz.le c (hf c hc))
    filter_upwards [supported c hz,h₂.eventually_lt h₁ h₃] with x hx ht
    exact ⟨hx.1,ht.trans_eq hx.2⟩
  obtain ⟨N,hN⟩ := rectangle (p:=fun t n => ∀ c ∈ s, 0 < counts c t n c.k ∧
    d.gap t < trial c t n) h
  refine ⟨N,?_⟩
  exact ((d.continuous_row _).continuousAt.eventually (lt_mem_nhds hi)).and
    (((d.gap_continuousAt hi).eventually_lt (reference_continuousAt P K hz.le) hd).and hN)

theorem failure_neighborhood (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hx : z ∉ valid P K) (hs : s.Finite) (hf : ∀ c ∈ s, c.fits P K) :
    ∃ (d : Center) (N : ℕ), d.fits P K ∧ ∀ᶠ t in 𝓝 z,
      0 < d.row t d.k ∧ d.gap t < reference P K t ∧
      ∀ n ≥ N, ∀ c ∈ s, 0 < counts c t n c.k ∧ d.gap t < trial c t n := by
  have hz' : 0 < z := hz.lt_of_ne fun he =>
    hx (unit_valid hp hk ⟨hz,he ▸ zero_le_one⟩)
  obtain ⟨d,hf',hi,hd⟩ := (failure_iff hp hk hz).mp hx
  obtain ⟨N,hN⟩ := longer_lose hp hk hz' d hi hd hs hf
  exact ⟨d,N,hf',hN⟩

end Patterns.Weighted.Joint
