import Patterns.DimerInsertion
import Patterns.GridValues

/-! Attach l free legs to m bounded lengths and a fixed delay ip.
Inclusion and exclusion now give exactly the integer grid coefficients. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def block (p l m i : ℕ) := parts (capped p) m ⊛ point (i*p) ⊛ parts unitPart l

theorem block_base (p l i : ℕ) :
    block p l 0 i=point (i*p) ⊛ parts unitPart l := by
  unfold block
  rw [Length.comm]
  exact identity_right _

theorem block_inner (p l m i : ℕ) :
    block p l (m+1) i=capped p ⊛ block p l m i := by
  rw [block,parts,Length.assoc]
  rfl

theorem block_free (p l m i : ℕ) : Free l (block p l m i) := by
  have hn (n : ℕ) : 0 ≤ parts (capped p) m n := by
    cases m with
    | zero => exact free_nn 0 n
    | succ m => exact ((capped_kernel p).factors (m+1) (by omega)).reg.nn n
  exact ⟨_,convolve_nn hn (point_nn _),(Length.assoc _ _ _).symm⟩

theorem block_outer (p l m i : ℕ) :
    unitPart ⊛ block p l m i=block p (l+1) m i := by
  rw [block,Length.swap,Length.swap unitPart,block]
  rfl

theorem point_add (a b : ℕ) : point a ⊛ point b=point (a+b) := by
  funext n
  rw [point_mul,point,point]
  split_ifs <;> first | rfl | omega

theorem block_delay (p l m i : ℕ) :
    point p ⊛ block p l m i=block p l m (i+1) := by
  rw [block,Length.swap,← Length.assoc (point p),point_add,block,Nat.add_mul,one_mul,add_comm p]

theorem capped_identity (p : ℕ) : unitPart=capped p+point p ⊛ unitPart := by
  rw [point_shift p unit_kernel.zero]
  funext n
  simp only [Pi.add_apply,unitPart,capped,delay]
  split_ifs <;> first | norm_num1; done | omega

theorem block_difference (p l m i : ℕ) :
    block p l (m+1) i=block p (l+1) m i-block p (l+1) m (i+1) := by
  rw [block_inner,eq_sub_iff_add_eq,← block_delay,← block_outer,
    ← Length.assoc (point p),← Length.add_left,← capped_identity]

theorem block_eq (p t l m i : ℕ) (hl : 1 ≤ l) :
    block p l m i t=(Grid.atom p t l m i:ℝ) := by
  unfold Grid.atom
  induction m generalizing i l with
  | zero =>
    obtain _|l := l
    · omega
    rw [block_base,point_shift _ (free_leg l).2.zero,delay,Grid.piece_zero,
      Grid.chooseAt,Nat.add_zero,Nat.add_sub_cancel]
    split
    next ht =>
      rw [show t-i*p=t-1-i*p+1 by omega,unit_choose]
      simp
    next ht => simp [Nat.sub_eq_zero_of_le (by omega : t ≤ i*p),(free_leg l).2.zero]
  | succ m ih =>
    rw [block_difference,Pi.sub_apply,Grid.piece_step,Int.cast_sub,ih _ _ (by omega),
      ih _ _ (by omega),show l+1+m=l+(m+1) by omega]

end Patterns.Weighted.Dimer
