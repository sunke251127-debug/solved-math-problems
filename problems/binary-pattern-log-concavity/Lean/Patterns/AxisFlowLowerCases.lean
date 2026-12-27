import Patterns.AxisFlowUpperCases
import Patterns.AxisFlowToUpper
import Patterns.AxisFlowTakeLower
import Patterns.AxisFlowLowSlack

/-!
# Covering pairs with more lower dimers

For excess one through three use the rapid growth
estimate. Starting at four the upper neighbor can
receive the removed dimer without changing total weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ}

theorem lower_cases (h : Strip p k s n a b)
    (ha : a=q+2*i) (hb : b+1=w+2*j)
    (hu : n=i*p+s+q+u) (hv : n=j*p+(s+2)+w+v)
    (hi : j < i) : Related p k n s a b i j := by
  have hp := h.width
  have h₁ := h.start_le
  have h₂ := h.separate
  have h₃ := h.hi
  have h₄ := h.order
  have he := span_eq (by omega : 2 ≤ p) hi.le
  by_cases hh : 2*v+11 ≤ 7*u
  · apply related_same (w:=w-1) (j:=j) (t:=u-2) (v:=v) h ha (by omega) (by omega) (by omega)
    exact .inr ⟨hi.le,by omega,by omega⟩
  have he' : v+3 ≤ u+(i-j)*(p-2) := by omega
  have hf : u+(i-j)*(p-2) ≤ v+5 := by omega
  obtain _|i := i
  · omega
  rcases le_or_gt (i+1-j) 3 with hd|hd
  · obtain ⟨ht,hy⟩ := near_slacks hp hd he' (by omega)
    exact related_drop (j:=j) (w:=w-1) (v:=v) h ha (by omega) hu (by omega)
      (by omega) ht hy
  obtain ⟨hv',ht,hy⟩ := far_slacks (s:=s) hp (by omega : 4 ≤ i+1-j) (by omega)
    he' hf (by omega)
  exact related_upper (j:=j) (w:=w-3) (v:=v-(p-4)) h ha (by omega) hu (by omega)
    (by omega) ht hy

theorem Strip.related (h : Strip p k s n a b) (i j : ℕ) : Related p k n s a b i j := by
  by_cases hl : part p n s a i = 0
  · exact related_zero (.inl hl) k
  by_cases hr : part p n (s+2) (b+1) j = 0
  · exact related_zero (.inr hr) k
  obtain ⟨q,u,ha,hu⟩ := part_support hl
  obtain ⟨w,v,hb,hv⟩ := part_support hr
  rcases le_or_gt i j with hi|hi
  · exact upper_cases h ha hb hu hv hi
  exact lower_cases h ha hb hu hv hi

end Patterns.Weighted.AxisFlow
