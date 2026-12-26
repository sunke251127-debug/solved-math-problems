import Patterns.JointCells

/-!
# A dichotomy for the shortest counterexample

On the right of a finite long-word root the shortest failing length
either tends to infinity or is eventually attained by one fixed center.
The statement is for the entire original family and needs no finite
global list of competing columns.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Filter Topology Set

def firstFails (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  fails P K c z ∧ ∀ d, fails P K d z → c.n ≤ d.n

def stable (P K : ℕ) (t : ℝ) : Prop :=
  ∃ c, ∀ᶠ z in 𝓝[>] t, firstFails P K c z

variable {P K : ℕ} {t : ℝ}

theorem stable.bounded (hs : stable P K t) : ¬escapes P K t := by
  obtain ⟨d,hd⟩ := hs
  intro h
  obtain ⟨z,hz,hz'⟩ := (hd.and (h d.n)).exists
  exact lt_irrefl _ (hz'.2 d hz.1)

theorem fixed_or_safe (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t) (N : ℕ)
    (hn : ∀ d : Center, d.n ≤ N → ¬∀ᶠ z in 𝓝[>] t, fails P K d z) :
    ∀ᶠ z in 𝓝[>] t, ∀ d, fails P K d z → N < d.n := by
  have hs : ∀ᶠ z in 𝓝[>] t, ∀ d ∈ box P K N, ¬fails P K d z := by
    apply (eventually_all_finite (box_finite P K N)).mpr
    intro d hd
    exact ((fails_pieces P K d).right ht).resolve_left (hn d hd.2.1)
  exact hs.mono fun _ h => safe_box hp hk h

theorem dichotomy (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t)
    (hf : ∀ᶠ z in 𝓝[>] t, ∃ c, fails P K c z) :
    stable P K t ∨ escapes P K t := by
  classical
  let p := fun n => ∃ c : Center, c.n = n ∧ ∀ᶠ z in 𝓝[>] t, fails P K c z
  by_cases h : ∃ n, p n
  · obtain ⟨d,hd,he⟩ := Nat.find_spec h
    have hn (c : Center) (hc : c.n ≤ d.n-1) : ¬∀ᶠ z in 𝓝[>] t, fails P K c z := by
      intro hh
      have hl := Nat.find_min' h (show p c.n from ⟨c,rfl,hh⟩)
      have := d.hn
      omega
    refine .inl ⟨d,?_⟩
    filter_upwards [he,fixed_or_safe hp hk ht _ hn] with z hz hs
    exact ⟨hz,fun c hc => by have := hs c hc; omega⟩
  · right
    intro N
    exact hf.and (fixed_or_safe hp hk ht N (fun d _ hd => h ⟨d.n,d,rfl,hd⟩))

theorem root_dichotomy (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) : stable P K t ∨ escapes P K t :=
  dichotomy hp hk ht.le (eventually_of_mem self_mem_nhdsWithin
    fun _ hz => all_above hp hk ht he hz)

theorem fixed_first_of_failure (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hx : t ∉ valid P K) : stable P K t := by
  obtain ⟨d,hf,hh⟩ := witness_open hp hk ht.le hx
  have hd : ∀ᶠ z in 𝓝[>] t, fails P K d z :=
    (hh.filter_mono nhdsWithin_le_nhds).mono fun _ h => ⟨hf,h⟩
  refine (dichotomy hp hk ht.le (hd.mono fun _ h => ⟨d,h⟩)).resolve_right ?_
  intro h
  obtain ⟨z,hz,hz'⟩ := (hd.and (h d.n)).exists
  exact lt_irrefl _ (hz'.2 d hz)

theorem fixed_first_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hv : t ∈ valid P K) :
    stable P K t ↔ ∃ c, contact P K c t ∧ ∀ᶠ z in 𝓝[>] t, fails P K c z := by
  constructor
  · rintro ⟨c,hc⟩
    have hh := hc.mono fun _ h => h.1
    exact ⟨c,contact_of_frequent hp hk ht hv hh.frequently,hh⟩
  · rintro ⟨c,hc,hf⟩
    exact (root_dichotomy hp hk ht he).resolve_right fun h =>
      (escape_iff hp hk ht he hv).mp h ⟨c,hc,hf.frequently⟩

end Patterns.Weighted.Joint
