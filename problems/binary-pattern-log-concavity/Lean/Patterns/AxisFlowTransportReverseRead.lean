import Patterns.AxisFlowTransportReverseApply

/-!
# Reading the two nonzero counts when one site is missing

The larger index uses all available slots in the upper row.
Its preceding central multiplicity is exactly i. The second
column is one shifted gate or more away, up to the boundary choice.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem reverse_read (hp : 2 ≤ p) (hi : 2*i=r+1)
    (hn : n = sliceStart p s r i a+2+t) :
    (rawSlice p s n r i a).hi = boxes p (s+1) 0 t ∧
    (rawSlice p s n r i a).prev = (i:ℝ)*boxes p s 1 (t+p) := by
  rw [raw_hi_at hp hi.le hn,raw_prev_at hp (by omega : 1 ≤ i) hi.le
    (by omega : n+(p-2)=sliceStart p s r i a+(t+p)),
    show r-i+1=i by omega,show r+1-2*i=0 by omega,show r+2-2*i=1 by omega,
    Nat.choose_self,Nat.cast_one,one_mul,Nat.choose_symm (by omega : 1 ≤ i),Nat.choose_one_right] <;> exact ⟨rfl,rfl⟩

theorem PairFrame.reverse_lengths (F : PairFrame p k s r w i j)
    (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a)) :
    ∃ t v, n=sliceStart p s r i a+2+t ∧ n=sliceStart p s w j a+v ∧ t+p ≤ v+1 := by
  have hd := F.width
  have hh := F.near'
  have h1 := (F.reverse_range hl).2.1
  have h2 := (F.distance a).1
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show sliceStart p s w j a ≤ n by omega)
  refine ⟨t,v,ht,hv,?_⟩
  have hi := Nat.mul_le_mul_left (p-2) (show j+1 ≤ i from F.lt)
  rw [Nat.mul_succ] at hi
  unfold sliceStart at ht hv
  omega

end Patterns.Weighted.AxisFlow
