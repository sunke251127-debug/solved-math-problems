import Patterns.CoverColumn
import Patterns.CoverTables
import Patterns.CoverLaws
import Patterns.CoverFull

/-!
# The unrestricted envelope and all finite minimizers

A global score bound transports the band statements without
any further estimates. Only the last theorem uses the two
independent assumptions pertaining to unbounded scores.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern LastShift Turning Filter Topology Set

variable {P K J N : ℕ} {z t a : ℝ}

def Exact (P K J N : ℕ) (z : ℝ) :=
  ∃ y, IsGLB (values P K z) y ∧ IsLeast (candidates P K J N z) y ∧
    ∀ c : Center, optimizer P K c z → c ∈ list P K J N

theorem Global.entries (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (a : ℕ) : ∃ N, ∀ z : ℝ, 0 ≤ z →
      IsGLB (values P K z) (minimum P K J z) ∧
      IsLeast (Cover.entries P K J N a z) (minimum P K J z) ∧
      ∀ c : Center, optimizer P K c z → c ∈ kept P K J N a := by
  obtain ⟨N,hN⟩ := band_entries hp hk h.1 a
  refine ⟨N,?_⟩
  intro z hz
  have hh := h.2 z hz
  exact ⟨hh.glb.mp (glb hp hk h.1 hz),(hN z hz).1,
    fun c hc => (hN z hz).2 c ((hh.best c).mp hc)⟩

theorem Global.exact_at (h : Global P K J) (hz : 0 ≤ z)
    (he : Complete P K J N z) : Exact P K J N z := by
  obtain ⟨y,hy,hl,hs⟩ := he
  have hh := h.2 z hz
  refine ⟨y,hh.glb.mp hy,hl,?_⟩
  intro c hc
  obtain ⟨hi,hf,hb,ho⟩ := (hh.best c).mp hc
  exact hs ⟨hf,hi,hb,ho.isGLB.unique hy⟩

theorem Global.no_root (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hi : firstOddAtLeast K ≤ P) : ∃ N, ∀ z : ℝ, 0 ≤ z → Exact P K J N z := by
  obtain ⟨N,hN⟩ := Ray.whole_axis hp hk h.1 hi
  exact ⟨N,fun z hz => h.exact_at hz (hN z hz)⟩

theorem Global.miss (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0) (hv : t ∉ valid P K) :
    ∃ N, ∀ z : ℝ, 0 ≤ z → Exact P K J N z := by
  rw [h.validity] at hv
  obtain ⟨N,hN⟩ := finite_of_miss hp hk h.1 ht hr hv
  exact ⟨N,fun z hz => h.exact_at hz (hN z hz)⟩

theorem Global.off_right (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0) (ha : t < a) :
    ∃ N, ∀ z : ℝ, 0 ≤ z → z ∉ Ioo t a → Exact P K J N z := by
  obtain ⟨N,hN⟩ := Cover.off_right hp hk h.1 ht hr ha
  exact ⟨N,fun z hz hu => h.exact_at hz (hN z hz hu)⟩

theorem Global.long_winners (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K)
    {w : ℕ → ℝ} {c : ℕ → Center} (hb : ∀ i, 0 ≤ w i ∧ optimizer P K (c i) (w i))
    (hn : Tendsto (fun i => (c i).n) atTop atTop) :
    P < firstOddAtLeast K ∧ ∃ t ∈ valid P K, 0 < t ∧
      firstCoeff P (firstOddAtLeast K) t = 0 ∧
      Tendsto w atTop (𝓝[>] t) ∧ ∀ᶠ i in atTop, Target P K (c i) := by
  rw [h.validity]
  exact Cover.long_winners (w:=w) (c:=c) hp hk h.1 (fun i =>
    ⟨(hb i).1,((h.2 _ (hb i).1).best _).mp (hb i).2⟩) hn

theorem envelope (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hb : OnBounded P K) (he : Recovery.Estimate P K) :
    ∃ J ≥ firstOddAtLeast K, ∀ a : ℕ, ∃ N, ∀ z : ℝ, 0 ≤ z →
      IsGLB (values P K z) (minimum P K J z) ∧
      IsLeast (entries P K J N a z) (minimum P K J z) ∧
      ∀ c : Center, optimizer P K c z → c ∈ kept P K J N a := by
  obtain ⟨J,hJ⟩ := (global_iff hp hk he).mpr hb
  exact ⟨J,hJ.1,hJ.entries hp hk⟩

end Patterns.Weighted.Cover
