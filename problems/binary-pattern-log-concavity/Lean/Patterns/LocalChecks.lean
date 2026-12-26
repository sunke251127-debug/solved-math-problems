import Patterns.LocalWitness

/-!
# A word length bound near each weight

Inside the cap, arbitrarily sparse detection by bounded columns
on each failing side of a valid point suffices for a whole neighborhood.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def Checks (P K N : ℕ) (z : ℝ) :=
  z ∈ cap P K → z ∉ valid P K → boundedFailure P K N z

def DetectsBoth (P K : ℕ) := ∀ s, Detection P K s

variable {P K N M : ℕ} {s : Side} {t z : ℝ}

theorem Checks.mono (h : Checks P K N z) (hl : N ≤ M) : Checks P K M z := by
  intro hz hx
  obtain ⟨c,hc,hf⟩ := h hz hx
  exact ⟨c,hc.trans hl,hf⟩

theorem checks_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    Checks P K N z ↔ (z ∈ valid P K ↔ z ∈ cap P K ∧ ¬boundedFailure P K N z) := by
  constructor
  · intro h
    refine ⟨fun hv => ⟨valid_subset_cap hp hk hv,?_⟩,fun hh => Classical.byContradiction fun hx =>
      hh.2 (h hh.1 hx)⟩
    rintro ⟨_,_,hf⟩
    exact invalid hp hk hf hv
  intro h hc hx
  by_contra hn
  exact hx (h.mpr ⟨hc,hn⟩)

theorem Detection.local_side (h : Detection P K s) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hv : t ∈ valid P K) : ∃ N, ∀ᶠ z in s.near t, Checks P K N z := by
  by_cases hh : Bad P K s t
  · obtain ⟨c,_,hc⟩ := (h t hv hh).crossing hp hk hv
    exact ⟨c.n,hc.mono fun _ h' _ _ => ⟨c,le_rfl,h'⟩⟩
  have hf : ∀ᶠ z in s.near t, ¬(z ∈ cap P K ∧ z ∉ valid P K) := not_frequently.mp hh
  exact ⟨0,hf.mono fun _ h' hz hx => (h' ⟨hz,hx⟩).elim⟩

theorem DetectsBoth.near (h : DetectsBoth P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (t : ℝ) : ∃ N, ∀ᶠ z in 𝓝 t, Checks P K N z := by
  by_cases hv : t ∈ valid P K
  · obtain ⟨l,hl⟩ := (h .left).local_side hp hk hv
    obtain ⟨r,hr⟩ := (h .right).local_side hp hk hv
    exact ⟨max l r,Side.combine (fun _ hh => (hh hv).elim)
      (hl.mono fun _ hh => hh.mono (le_max_left _ _))
      (hr.mono fun _ hh => hh.mono (le_max_right _ _))⟩
  rcases le_or_gt 0 t with ht|ht
  · obtain ⟨c,hc,hf⟩ := witness_open hp hk ht hv
    exact ⟨c.n,hf.mono fun _ hh _ _ => ⟨c,le_rfl,hc,hh⟩⟩
  refine ⟨0,?_⟩
  filter_upwards [gt_mem_nhds ht] with z hz hc
  exact (hz.not_ge hc.1).elim

theorem detects_of_near (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : ∀ t ∈ valid P K, ∃ N, ∀ᶠ z in 𝓝 t, Checks P K N z) :
    DetectsBoth P K := by
  intro s t hv hf
  obtain ⟨N,hN⟩ := h t hv
  refine ⟨2*N,?_⟩
  apply (hf.and_eventually (hN.filter_mono (s.le t))).mono
  rintro z ⟨⟨hz,hx⟩,hh⟩
  obtain ⟨c,hn,hc⟩ := hh hz hx
  have h₁ := visible c hp hk hc.1 hc.2.1 hc.2.2.le
  have h₂ := score_le c hc.2.1
  exact ⟨hz,c,by omega,by omega,hc⟩

end Patterns.Weighted.LocalAxis
