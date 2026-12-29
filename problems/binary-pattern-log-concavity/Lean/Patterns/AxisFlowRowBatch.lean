import Patterns.AxisFlowRowPairTest
import Patterns.AxisFlowRegular
import Patterns.AxisFlowFibreBase

/-!
# From a pair to an arbitrary unmarked row

The spectral factors of the path have nonnegative pair
weights. Convolution adds two to the parameter for each
such factor, and one for a single remaining tile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer PathSpectrum

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem empty_condition : Condition 0 (parts unitPart 0) := by
  have hm : moment (parts unitPart 0)=0 := by
    funext n
    by_cases h : n=0 <;> simp [moment,parts,h]
  intro i j _
  simp [test,margin,wedge,hm,lag,convolve]

theorem prepend (hf : Kernel F) (ht : Condition s F) (hg : Smooth G)
    (hu : Condition t G) : Condition (s+t) (F ⊛ G) := by
  rcases hg with he|he
  · rw [he,identity_right]
    intro i j hij
    have h := (show Smooth F from Or.inr hf).extend unit_kernel.nn i j hij
    have hx := ht i j hij
    unfold test margin wedge at hx ⊢
    rw [Nat.cast_add]
    linarith only [hx,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) t)]
  exact ht.product hf he hu

theorem batch_condition (hz : 0 ≤ z) {v : List ℝ} (hv : InRange v) :
    Condition (2*v.length) (Dimer.batch 3 z v) := by
  induction v with
  | nil => exact empty_condition
  | cons a v ih =>
    have ha := mul_nonneg (hv a (by simp)).1 hz
    have ht : InRange v := fun b hb => hv b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons,Nat.mul_succ,add_comm,Dimer.batch]
    exact prepend (short_kernel (Or.inr rfl) ha) (pair_condition ha)
      (batch_smooth (regular_pairs (Or.inr rfl) hz) ht) (ih ht)

theorem path_condition (hz : 0 ≤ z) (j : ℕ) : Condition j (unmarked 3 z j) := by
  obtain ⟨v,hv,hl,he⟩ := path_split j
  have ht := batch_condition hz hv
  rcases (show j=2*v.length ∨ j=2*v.length+1 by omega) with h|h
  · subst j
    rw [unmarked,he,batch_eq]
    exact ht
  subst j
  rw [unmarked,he,batch_plus]
  have hb := prepend (step_kernel _) ordinary_condition
    (batch_smooth (regular_pairs (Or.inr rfl) hz) hv) ht
  rw [Nat.add_comm 1] at hb
  exact hb

theorem bare_tiles (m : Model Z) (c i : ℕ) :
    Condition (c+i) (tiles (Weighted.bare m) 3 c i) := by
  induction c with
  | zero =>
    rw [tiled_bare,zero_add]
    exact path_condition m.hz i
  | succ c ih =>
    rw [← Dimer.extra,show c+1+i=1+(c+i) by omega]
    exact prepend unit_kernel free_condition
      (Fibre.bare_smooth (Fibre.short_path (Or.inr rfl) m.hz) _ _) ih

end RowNewton

end Patterns.Weighted.AxisFlow
