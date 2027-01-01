import GroveParts
import GroveProfile

/-! Isolate four residue classes and merge the child lists. Empty slots remain present as zeros. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
def high (h j : ℕ) := h-times j
def gapWidth (h j : ℕ) := h-unitWidth j
def heap (x y z : ℕ) : Multiset ℕ :=
  (x+y) ::ₘ (x+y+z) ::ₘ (x+z) ::ₘ 0 ::ₘ 0
def extras (x y z : ℕ) : Multiset ℕ := x ::ₘ y ::ₘ z ::ₘ 0
def roots (x y z : ℕ) : Multiset ℕ :=
  (x+y) ::ₘ (x+z) ::ₘ extras x y z
def children (K : Rows) := K.sum.filter fun j => j≠0
def slots (x y z : ℕ) (U : Multiset ℕ) (K : Rows) :=
  heap x y z + Multiset.replicate (2*U.card) 0 + K.sum
def columns (h : ℕ) (L U V : Multiset ℕ) :=
  L.map times+U.map unitWidth+U.map (high h)+V.map (gapWidth h)

theorem cons_plus (a : ℕ) (M : Multiset ℕ) : a ::ₘ M={a}+M := rfl

theorem short_columns (h : ℕ) (U : Multiset ℕ) :
    shorts h U=U.map unitWidth+U.map (high h)+(Multiset.replicate (2*U.card) 0).map times := by
  induction U using Multiset.induction_on with
  | empty => simp [shorts]
  | @cons a U ih =>
    have z : 2*(U.card+1)=2+2*U.card := by omega
    have w : (Multiset.replicate 2 0).map times=({0} : Multiset ℕ)+{0} := rfl
    rw [shorts,Multiset.map_cons,Multiset.sum_cons,← shorts,ih,shortRow,
        Multiset.card_cons,z,Multiset.replicate_add,Multiset.map_add,w,
        Multiset.map_cons,Multiset.map_cons]
    simp only [high,cons_plus,add_zero]
    ac_rfl

theorem tall_columns (h : ℕ) (K : Rows) :
    talls h K=K.sum.map times+(K.map node).map (gapWidth h) := by
  induction K using Multiset.induction_on with
  | empty => simp [talls]
  | @cons C K ih =>
    rw [talls,Multiset.map_cons,Multiset.sum_cons,← talls,ih,
      Multiset.sum_cons,Multiset.map_add,Multiset.map_cons,Multiset.map_cons]
    simp only [tallRow,gapWidth,cons_plus]
    ac_rfl

theorem all_columns (x y z h : ℕ) (U : Multiset ℕ) (K : Rows) :
    stem x y z+(shorts h U+talls h K)=columns h (slots x y z U K) U (K.map node) := by
  have a : stem x y z=(heap x y z).map times := rfl
  rw [columns,slots,a,short_columns,tall_columns,Multiset.map_add,Multiset.map_add]
  ac_rfl

end Forests
end Hex.Honey
