import Patterns.AxisFlowTwoPieces
import Patterns.SpaceSupport

/-!
# A fixed pair of rows with the two boundary choices made

The left center has a+1 slots and the right center
has b slots. Either side can already have lost one
slot at its boundary. All lengths here use offset zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ}

structure Strip (p k s n a b : ℕ) : Prop where
  width : 55 ≤ p
  score : 278 ≤ k
  order : k ≤ s+1
  lo : k ≤ a+2
  hi : a ≤ k
  end_le : b ≤ k+1
  start_le : a ≤ b
  separate : b ≤ a+2
  short : 4*n ≤ 3*(k+1)*p

def part (p n s r i : ℕ) := Space.core p s n r i 0

theorem part_nn (p n s r i : ℕ) : 0 ≤ part p n s r i :=
  Space.core_nn _ _ _ _ _ _

theorem part_over (h : r < 2*i) (p n s : ℕ) : part p n s r i = 0 :=
  Space.over h _ _ _ _

theorem part_piece (hr : r=q+2*i) (hn : n=i*p+s+q+t) :
    part p n s r i = piece p s q i t := by
  rw [part,hr]
  exact piece_core (by omega)

theorem part_support (h : part p n s r i ≠ 0) :
    ∃ q t : ℕ, r=q+2*i ∧ n=i*p+s+q+t := by
  have hr : 2*i ≤ r := le_of_not_gt fun he => h (part_over he p n s)
  have hn : i*p+s+(r-2*i) ≤ n := by
    by_contra! hc
    apply h
    rw [part,Space.core,Space.below (by omega : n < 0+i*p+s+(r-2*i)),mul_zero]
  exact ⟨r-2*i,n-(i*p+s+(r-2*i)),by omega,by omega⟩

def prior (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => f i

theorem prior_nn {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ prior f i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact h i

end Patterns.Weighted.AxisFlow
