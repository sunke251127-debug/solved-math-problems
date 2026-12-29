import Patterns.AxisFlowLooseFlatShift

/-!
# The five choices cover every pair of dimer counts

Apply the comparison to the two boundary choices
independently. Both statements allow any length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_right (h : LooseStrip p k s a b)
    (ha : a=q+2*i) (hb : b+1=w+2*j)
    (hu : n=i*p+s+q+u) (hv : n=j*p+(s+2)+w+v)
    (hi : i ≤ j) : LooseRelated p k n s a b i j := by
  have hp := h.width
  have h₁ := h.start_le
  have h₂ := h.separate
  have he := span_eq (by omega : 2 ≤ p) hi
  by_cases hc : 1 ≤ w ∧ q+1 < 3*(w+1)
  · apply loose_same (w:=w-1) (t:=u-2) (j:=j) h ha (by omega) (by omega) (v:=v) (by omega)
    exact .inl ⟨hi,by omega,by omega⟩
  have hj : i < j := by omega
  obtain _|j := j
  · omega
  by_cases hq : q=0
  · have hh : j=i := by omega
    subst j
    rw [Nat.succ_mul] at hv
    exact loose_full (v:=v) (i:=i) h (by omega) (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
  have hf := span_eq (by omega : 2 ≤ p) (by omega : i ≤ j)
  rw [Nat.succ_mul] at hv
  apply loose_lower (i:=i) (q:=q-1) (t:=u-p) h (by omega) hb (by omega)
    (v:=v) (by rw [Nat.succ_mul]; omega) (by omega) (by omega) (by omega)
  omega

theorem loose_left (h : LooseStrip p k s a b)
    (ha : a=q+2*i) (hb : b+1=w+2*j)
    (hu : n=i*p+s+q+u) (hv : n=j*p+(s+2)+w+v)
    (hi : j < i) : LooseRelated p k n s a b i j := by
  have hp := h.width
  have h₁ := h.start_le
  have h₂ := h.separate
  have h₃ := h.hi
  have h₄ := h.order
  have he := span_eq (by omega : 2 ≤ p) hi.le
  by_cases hh : 2*v+11 ≤ 7*u
  · apply loose_same (w:=w-1) (j:=j) (t:=u-2) (v:=v) h ha (by omega) (by omega) (by omega)
    exact .inr ⟨hi.le,by omega,by omega⟩
  have he' : v+3 ≤ u+(i-j)*(p-2) := by omega
  have hf : u+(i-j)*(p-2) ≤ v+5 := by omega
  obtain _|i := i
  · omega
  rcases hp.eq_or_lt with h₀|h₀
  · subst p
    exact loose_flat (w:=w-3) (j:=j) (v:=v) h ha (by omega) hu (by omega) (by omega) (by omega)
  rcases le_or_gt (i+1-j) 3 with hd|hd
  · obtain ⟨ht,hy⟩ := loose_near h₀ hd he' (by omega)
    exact loose_delete (j:=j) (w:=w-1) (v:=v) h h₀ ha (by omega) hu (by omega)
      (by omega) ht hy
  obtain ⟨hv',ht,hy⟩ := loose_far (s:=s) h₀ (by omega : 4 ≤ i+1-j) (by omega)
    he' hf (by omega)
  exact loose_upper (j:=j) (w:=w-3) (v:=v-(p-4)) h h₀ ha (by omega) hu (by omega)
    (by omega) ht hy

theorem LooseStrip.related (h : LooseStrip p k s a b) (n i j : ℕ) : LooseRelated p k n s a b i j := by
  by_cases hl : part p n s a i = 0
  · exact loose_zero (.inl hl) k
  by_cases hr : part p n (s+2) (b+1) j = 0
  · exact loose_zero (.inr hr) k
  obtain ⟨q,u,ha,hu⟩ := part_support hl
  obtain ⟨w,v,hb,hv⟩ := part_support hr
  rcases le_or_gt i j with hi|hi
  · exact loose_right h ha hb hu hv hi
  exact loose_left h ha hb hu hv hi

end Patterns.Weighted.AxisFlow
