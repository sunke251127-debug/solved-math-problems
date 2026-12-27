import Patterns.AxisFlowGeoBlock

/-!
# An affine family of bounds on the variance

For each real test value the bound is additive over
independent blocks. The witness l is the expected number
of single steps. The estimate retains the improvement
when this number is small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

def VarianceLine (p i : ℕ) (q u v : ℝ) : Prop :=
  ∃ l : ℝ, 0 ≤ l ∧ l ≤ i ∧
    u = i*(p:ℝ)/2-l*displacement p q ∧
    ∀ x : ℝ, v ≤ 2*(i:ℝ)*x^2+l*(variance p q+2*displacement p q^2-4*x*displacement p q)

theorem VarianceLine.zero (p : ℕ) (q : ℝ) : VarianceLine p 0 q 0 0 := by
  refine ⟨0,le_rfl,by simp,by simp,fun x => ?_⟩
  simp

theorem VarianceLine.one (p : ℕ) (q : ℝ) :
    VarianceLine p 1 q (1+mean p q) (variance p q) := by
  refine ⟨1,zero_le_one,by simp,?_,fun x => ?_⟩
  · rw [displacement,Nat.cast_one]
    ring
  rw [Nat.cast_one]
  linarith only [sq_nonneg (x-displacement p q)]

theorem VarianceLine.pair (hp : 0 < p) (hz : 0 ≤ z) (hq : 0 < q) (hu : q < 1) :
    VarianceLine p 2 q (blockMean p z q) (blockVar p z q) := by
  obtain ⟨hl,hr⟩ := blockPart_range hp hz hq hu
  refine ⟨2*blockPart p z q,by positivity,?_,?_,fun x => ?_⟩
  · norm_num
    <;> linarith
  · rw [blockMean,Nat.cast_ofNat]
    ring
  rw [blockVar,Nat.cast_ofNat]
  linarith only [sq_nonneg (x-blockPart p z q*displacement p q)]

theorem VarianceLine.add (h : VarianceLine p i q u v) (h' : VarianceLine p j q x y) :
    VarianceLine p (i+j) q (u+x) (v+y) := by
  obtain ⟨k,hk,hu,he,hv⟩ := h
  obtain ⟨l,hl,hw,hy,ht⟩ := h'
  refine ⟨k+l,add_nonneg hk hl,?_,?_,fun t => ?_⟩
  · rw [Nat.cast_add]
    exact add_le_add hu hw
  · rw [he,hy,Nat.cast_add]
    ring
  rw [Nat.cast_add]
  linarith only [hv t,ht t]

theorem VarianceLine.nonneg (h : VarianceLine p i q u v) (hp : 0 < p)
    (hq : 0 < q) (hu : q < 1) : 0 ≤ u := by
  obtain ⟨l,hl,hi,he,_⟩ := h
  rw [he,displacement]
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (Nat.cast_nonneg (α:=ℝ) p),
    mul_nonneg hl (mean_nonneg hp hq hu),hl]

end Patterns.Weighted.AxisFlow
