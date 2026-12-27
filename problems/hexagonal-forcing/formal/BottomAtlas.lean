import BottomGraph
import BottomRange

/-! The attained set of minimum-exponent coefficients, its size and both endpoints. -/
namespace Hex.Honey.Radial
open Finset Charge Grow
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {k n r z : ℕ} {W L : List ℕ} {A B : Finset Pt}

def bottoms (k : ℕ) : Set ℕ := {z | ∃ A, JointOptimal A k ∧ frequency A k=z}

theorem bottoms_image (k : ℕ) : bottoms k=(fun f => f k) '' jointSpectra k := by
  ext z
  constructor
  · rintro ⟨A,a,rfl⟩
    exact ⟨frequency A,⟨A,a,rfl⟩,rfl⟩
  rintro ⟨_,⟨A,a,rfl⟩,rfl⟩
  exact ⟨A,a,rfl⟩

theorem bottoms_finite (k : ℕ) : (bottoms k).Finite := by
  rw [bottoms_image]
  exact (all_spectra_finite k).1.image _

theorem bottoms_size (g : CompleteLaw) (v : T 6=1) (p : 1≤k) : (bottoms k).ncard=T k := by
  rw [bottoms_image,T]
  apply Set.InjOn.ncard_image
  rintro _ ⟨A,a,rfl⟩ _ ⟨B,b,rfl⟩ h
  exact (across_bottom g v p a b).mp h

theorem Family.bottom_member (h : Family k n r) (w : W ∈ words (n+1) r) :
    readout k W k ∈ bottoms k := by
  obtain ⟨A,a,e⟩ := h.realize W w
  exact ⟨A,a,congrFun e k⟩

theorem Family.bottom_bound (h : Family k n r) (p : 0<n) (u : z ∈ bottoms k) :
    readout k (Low.central n r) k≤z ∧ z≤readout k (Low.peak n r) k := by
  obtain ⟨A,a,rfl⟩ := u
  obtain ⟨W,w,e⟩ := h.member a
  rw [e]
  obtain ⟨l,s⟩ := words_iff.mp w
  exact Low.bounds p s h.small l k

theorem Family.bottom_ends (h : Family k n r) (p : 0<n) :
    IsLeast (bottoms k) (series (0:ℕ) (Low.central n r)) ∧
    IsGreatest (bottoms k) (series (0:ℕ) (Low.peak n r)) := by
  rw [← word_bottom k,← word_bottom k]
  have w : Low.central n r ∈ words (n+1) r :=
    words_iff.mpr ⟨Low.central_length _ _,Low.central_sum _ _⟩
  have x : Low.peak n r ∈ words (n+1) r :=
    words_iff.mpr ⟨Low.peak_length p h.small,Low.peak_sum n h.small⟩
  exact ⟨⟨h.bottom_member w,fun _ u => (h.bottom_bound p u).1⟩,
    ⟨h.bottom_member x,fun _ u => (h.bottom_bound p u).2⟩⟩

theorem Family.bottom_word (h : Family k n r) (D : World) (a : JointOptimal D.A k)
    (w : W ∈ words (n+1) r) :
    frequency D.A k=series (0:ℕ) W ↔ D.Reading n W := by
  obtain ⟨L,v,e⟩ := h.member a
  rw [← word_bottom k,h.read_iff D a,e,reads_eq v w h.small,and_iff_right w]

theorem Family.bottom_central (h : Family k n r) (p : 0<n) (D : World)
    (a : JointOptimal D.A k) :
    IsLeast (bottoms k) (frequency D.A k) ↔ D.Reading n (Low.central n r) := by
  rw [← h.bottom_word D a (words_iff.mpr ⟨Low.central_length _ _,Low.central_sum _ _⟩)]
  have m := (h.bottom_ends p).1
  exact ⟨fun u => u.unique m,fun e => e.symm ▸ m⟩

theorem Family.bottom_peak (h : Family k n r) (p : 0<n) (D : World)
    (a : JointOptimal D.A k) :
    IsGreatest (bottoms k) (frequency D.A k) ↔ D.Reading n (Low.peak n r) := by
  rw [← h.bottom_word D a (words_iff.mpr ⟨Low.peak_length p h.small,Low.peak_sum n h.small⟩)]
  have m := (h.bottom_ends p).2
  exact ⟨fun u => u.unique m,fun e => e.symm ▸ m⟩

end Hex.Honey.Radial
