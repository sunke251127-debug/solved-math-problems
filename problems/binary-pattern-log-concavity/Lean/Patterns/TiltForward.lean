import Patterns.TiltEdges
import Patterns.TiltIntervals

/-! An adjacent-ratio condition that excludes an artificial lower
endpoint. All comparisons are polynomial, including the zero just
beyond the natural right endpoint of the reference. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {i j m n k : ℕ} {a b f g : Coeffs} {r x y : ℝ}

/-- Forward second difference of the adjacent ratios, multiplied by
the three positive denominators. -/
def curve (g : Coeffs) (j : ℕ) :=
  g (j+2)*(g (j+1)^2-g j*g (j+2)) - g j*(g (j+2)^2-g (j+1)*g (j+3))

def StrictForward (n : ℕ) (g : Coeffs) := ∀ j, j+2 ≤ n → 0 < curve g j

def Forward (n : ℕ) (g : Coeffs) := ∀ j, j+2 ≤ n → 0 ≤ curve g j

theorem Row.mul (ha : Row m a) (hb : Row m b) : Row m (a*b) := by
  refine ⟨fun i => mul_nonneg (ha.nn _) (hb.nn _),fun i hi => by simp [ha.off i hi],?_⟩
  intro i j d hij
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (a (i+d))]
  exact mul_le_mul (ha.cross _ _ _ hij) (hb.cross _ _ _ hij)
    (mul_nonneg (hb.nn _) (hb.nn _)) (mul_nonneg (ha.nn _) (ha.nn _))

private theorem ratio_from (ha : ∀ i, 0 ≤ a i) (hb : Row n b)
    (hz : ∀ x, x < i → a x=0) (j : ℕ) :
    convolve a b (i+j) * b (j+1) ≤ convolve a b (i+j+1)* b j := by
  unfold convolve
  rw [sum_range_succ _ (i+j+1),add_mul]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg (ha _) (hb.nn _)) (hb.nn _))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro x hx
  have hv := mem_range.mp hx
  by_cases hi : x < i
  · simp [hz _ hi]
  · rw [mul_assoc,mul_assoc,show i+j+1-x=i+j-x+1 by omega]
    exact mul_le_mul_of_nonneg_left (hb.cross _ _ 1 (by omega : i+j-x ≤ j)) (ha _)

private theorem slope_bounds (h : Hit m n f g k r a b) (hf : Base m f)
    (hg : Row n g) (hi : 0 < a (i+1)) (hz : a i=0) (he : k=i+1+j)
    (hx : mix f g a b k = x*mix f g a b (k+1))
    (hy : mix f g a b (k+2) = y*mix f g a b (k+1)) :
    x*(g*b) (j+1) ≤ (g*b) j ∧ (g*b) (j+2) ≤ y*(g*b) (j+1) := by
  have hl (u : ℕ) (hu : u < i+1) : (f*a) u = 0 := by
    by_cases hn : a u = 0
    · simp [hn]
    · exact (hz.not_gt (h.left.interval (by omega : u ≤ i) (by omega)
        ((h.left.nn _).lt_of_ne (Ne.symm hn)) hi)).elim
  have hc (v : ℕ) : mix f g a b (i+1+v) * (g*b) (v+1) ≤
      mix f g a b (i+1+v+1) * (g*b) v :=
    ratio_from (hf.nonneg h.left) (hg.mul h.right) hl v
  have h₀ := hc j
  have h₁ := hc (j+1)
  rw [← he,hx] at h₀
  rw [show i+1+(j+1)=k+1 by omega,hy] at h₁
  constructor
  · apply le_of_mul_le_mul_left _ h.mid
    linarith only [h₀]
  · apply le_of_mul_le_mul_left _ h.mid
    linarith only [h₁]

private theorem conflict (hg : Row n g) (hc : 0 < curve g j)
    (hx : x*g (j+1) ≤ g j) (hy : g (j+2) ≤ y*g (j+1))
    (hl : 0 ≤ y*g j + x*g (j+2) - 2*x*y*g (j+1))
    (hu : y*g (j+1) + x*g (j+3) - 2*x*y*g (j+2) ≤ 0) : False := by
  have h₀ := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (hg.adj (j+1)))
  have h₁ := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (hg.adj j))
  have h₂ := mul_le_mul_of_nonneg_right hu (mul_nonneg (hg.nn (j+1)) (hg.nn (j+1)))
  have h₃ := mul_le_mul_of_nonneg_right hl (mul_nonneg (hg.nn (j+2)) (hg.nn (j+1)))
  unfold curve at hc
  linarith only [hc,h₀,h₁,h₂,h₃]

private theorem curve_tip {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hp : 0 < curve g j)
    (he : ∀ l, j ≤ l → l ≤ j+3 → b l=g l*(c*t^l)) : 0 < curve b j := by
  have hh : curve b j = c^3 * (t^j)^3 * t^4 * curve g j := by
    unfold curve
    rw [he j le_rfl (by omega),he (j+1) (by omega) (by omega),
        he (j+2) (by omega) (by omega),he (j+3) (by omega) (by omega)]
    simp only [pow_add]
    ring
  rw [hh]
  positivity

theorem lower_edge (h : Hit m n f g k r a b) (hf : Base m f) (hg : Base n g)
    (hc : StrictForward n g) (hl : Row n g) (hr : 0 < r) (hu : Universal m n f g k r)
    (hb : Geo b) (he : i+1+j=k+1) (hi : 0 < a (i+1)) (hj : 0 < b j) (hn : j < n) :
    0 < a i := by
  by_contra hx
  have hz := le_antisymm (le_of_not_gt hx) (h.left.nn i)
  obtain ⟨d,hd,c,t,hc',ht,hh⟩ := h.raise hf hg hu hi hz he.symm hj hb
  obtain ⟨u,v,huv,hu',hv⟩ := (mix_pos_iff hf hg hd.left hd.right).mp (hd.low hf hg hr)
  have hus : i+1 ≤ u := by
    by_contra! hs
    exact hz.not_gt (hd.left.interval (by omega : u ≤ i) (by omega) hu' hi)
  cases j with
  | zero => omega
  | succ j =>
    have hdj := hd.right.interval (by omega : v ≤ j) (by omega) hv
      (hh (j+1) (Or.inr ⟨le_rfl,hn.le⟩)).2
    have hc'' : 0 < curve (g*d) j := by
      refine curve_tip hc' ht (hc j (by omega)) ?_
      intro l h₁ h₂
      by_cases hn' : n < l
      · simp [hg.off l hn']
      · rw [Pi.mul_apply,(hh l (by
          rcases h₁.eq_or_lt with h|h
          · exact Or.inl (h ▸ hdj)
          · exact Or.inr ⟨h,by omega⟩)).1]
    obtain ⟨x,y,_,_,hr',hx,hy⟩ := hd.slopes hf hg hr
    obtain ⟨h₀,h₁⟩ := slope_bounds hd hf hl hi hz (by omega : k=i+1+j) hx hy
    obtain ⟨hp,hq⟩ := edge_signs hd hf hu hi hz (by omega : k=i+1+j) hr' hx hy
    exact conflict (hl.mul hd.right) hc'' h₀ h₁ hp hq

end Patterns.Relative
