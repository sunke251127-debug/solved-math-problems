import Patterns.AxisFlowTakeUpper
import Patterns.AxisFlowToLower

/-!
# Covering pairs with at least as many upper dimers

A positive upper ordinary count usually permits
unchanged indices. In the other cases j is strictly
larger, so the predecessor index exists.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ}

theorem span_eq (hp : 2 ≤ p) (h : i ≤ j) :
    j*p=i*p+(j-i)*(p-2)+2*(j-i) := by
  have he : (j-i)*(p-2)+2*(j-i)=(j-i)*p := by
    rw [mul_comm 2,← Nat.mul_add,Nat.sub_add_cancel hp]
  rw [Nat.add_assoc,he,← Nat.add_mul,Nat.add_sub_of_le h]

theorem upper_cases (h : Strip p k s n a b)
    (ha : a=q+2*i) (hb : b+1=w+2*j)
    (hu : n=i*p+s+q+u) (hv : n=j*p+(s+2)+w+v)
    (hi : i ≤ j) : Related p k n s a b i j := by
  have hp := h.width
  have h₁ := h.start_le
  have h₂ := h.separate
  have he := span_eq (by omega : 2 ≤ p) hi
  by_cases hc : 1 ≤ w ∧ q+1 < 3*(w+1)
  · apply related_same (w:=w-1) (t:=u-2) (j:=j) h ha (by omega) (by omega) (v:=v) (by omega)
    exact .inl ⟨hi,by omega,by omega⟩
  have hj : i < j := by omega
  obtain _|j := j
  · omega
  by_cases hq : q=0
  · have hh : j=i := by omega
    subst j
    rw [Nat.succ_mul] at hv
    exact related_full (v:=v) (i:=i) h (by omega) (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
  have hf := span_eq (by omega : 2 ≤ p) (by omega : i ≤ j)
  rw [Nat.succ_mul] at hv
  apply related_lower (i:=i) (q:=q-1) (t:=u-p) h (by omega) hb (by omega)
    (v:=v) (by rw [Nat.succ_mul]; omega) (by omega) (by omega) (by omega)
  omega

end Patterns.Weighted.AxisFlow
