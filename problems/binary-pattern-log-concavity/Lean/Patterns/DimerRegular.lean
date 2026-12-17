import Patterns.DimerGather

/-! Log-concavity and the slope order for arbitrary numbers of
slots, both literal boundaries, and every nonnegative number of free legs. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

open PathSpectrum

variable (m : Model) (p : ℕ)

theorem two_regular (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1) :
    Kernel (tiles m p 0 2) ∧ Slope (tiles m p 0 2) := by
  rw [boundary_tiling,unmarked_next,unmarked_zero,unmarked_one,identity_right]
  rcases hb with he|he
  · rw [he,zero_smul,add_zero]
    have ht : Cone p 2 2 (Grid.two 0 1) (pair p m.z) :=
      two_plain (by decide) m.hz (by simpa using m.hz')
    exact ⟨(pair_padded hp ⟨m.hz,by linarith only [m.hz']⟩).reg,
      ht.slope hp (by decide) Grid.two_plain_slope⟩
  rw [he,one_smul]
  have ht := two_edge (p:=p) m.hz m.hz'
  exact ⟨ht.kernel hp (by decide) Grid.two_edge_kernel,
    ht.slope hp (by decide) Grid.two_edge_slope⟩

theorem regular_base (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    (j : ℕ) (hj : 1 ≤ j) : Kernel (tiles m p 0 j) ∧ Slope (tiles m p 0 j) := by
  rcases hj.eq_or_lt with h|h
  · subst j
    exact ⟨by rw [tiles,identity_right]; exact edge_kernel _ m.hb,initial_slope m p 0 hb⟩
  rcases (show 2 ≤ j from h).eq_or_lt with h|h
  · subst j; exact two_regular m p hp hb
  obtain ⟨s,hs,hl,he⟩ := path_split j
  have hu := bounded (m:=m) hs
  rcases (show j=2*s.length ∨ j=2*s.length+1 by omega) with hh|hh
  · subst j
    rcases hb with hb|hb
    · have hh : tiles m p 0 (2*s.length)=batch p m.z s := by
        obtain ⟨k,hk⟩ : ∃ k, 2*s.length=k+1 := ⟨2*s.length-1,by omega⟩
        rw [hk,boundary_tiling,hb,zero_smul,add_zero,← hk,even_batch m p he]
      rw [hh]
      exact ⟨(plain_even hp hu (by omega)).reg,(plain_even hp hu (by omega)).slope⟩
    obtain _|⟨a,s⟩ := s
    · simp at h
    rw [List.length_cons,Nat.mul_succ] at he ⊢
    exact (boundary_even m p hb hs he).regular (even_room hp hu (by omega))
  · subst j
    rcases hb with hb|hb
    · rw [boundary_tiling,hb,zero_smul,add_zero,odd_batch m p he]
      exact ⟨(plain_odd hp hu (by omega)).reg,(plain_odd hp hu (by omega)).slope⟩
    exact (boundary_odd m p hb hs he).regular (odd_room hp hu (by omega))

theorem regular (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    (c j : ℕ) (hs : 1 ≤ c+j) : Kernel (tiles m p c j) ∧ Slope (tiles m p c j) := by
  cases j with
  | zero =>
    obtain _|c := c
    · omega
    rw [tiles]
    exact (free_leg c).symm
  | succ j =>
    induction c with
    | zero => exact regular_base m p hp hb _ (by omega)
    | succ c ih =>
      obtain ⟨hk,ht⟩ := ih (by omega)
      rw [← extra]
      exact ⟨unit_kernel.product hk,slope_unit.product ht unit_kernel hk⟩

theorem all_ordered (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    (c j : ℕ) : Ordered m p c j := by
  cases j with
  | zero => exact ordered_start _ _ _
  | succ j => exact (regular m p hp hb c (j+1) (by omega)).2.prefix (tiles_nn _ _ _ _)

theorem all_insertions (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    (c j n : ℕ) (hj : 1 ≤ j) (hn : 0 < tiles m p c j n) (ha : 0 < tiles m p c (j+1) n) :
    available (c+(j+1)) (tiles m p c (j+1)) n + loss p m.z <
      available (c+j) (tiles m p c j) n := by
  obtain _|j := j
  · omega
  exact insertion_loss m p c hp (by rcases hb with h|h <;> simp [h]) j n
    (fun t _ => all_ordered m p hp hb c t) (regular m p hp hb c (j+1) (by omega)).2 hn ha

end Patterns.Weighted.Dimer
