import Patterns.TiltLocalize

/-! One-coordinate variations at the bottom of a support interval.
Both directions are allowed for an optimizer, without any slope
assumption on the multiplier. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length Filter Topology

variable {i j m n k : ℕ} {a b f g : Coeffs} {r x y : ℝ}

def bump (a : Coeffs) (i : ℕ) (t : ℝ) (j : ℕ) :=
  if j = i then a j + t else a j

theorem mix_bump (f g a b : Coeffs) (t : ℝ) (h : i ≤ k) :
    mix f g (bump a i t) b k = mix f g a b k + t * f i * (g*b) (k-i) := by
  unfold mix convolve
  have he (j : ℕ) : (f*bump a i t) j * (g*b) (k-j) =
      (f*a) j * (g*b) (k-j) + if j=i then t*f j*(g*b) (k-j) else 0 := by
    simp only [Pi.mul_apply,bump]
    split <;> ring
  simp only [he,sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega : i < k+1))]

private theorem changed (ha : Row m a) (hi : i ≤ m) (hl : ∀ j, j < i → a j = 0)
    (hp : 0 < a i ∨ 0 < a (i+1)) {t : ℝ} (ht : 0 < a i+t)
    (hc : (a i+t) * a (i+2) ≤ a (i+1)^2) : Row m (bump a i t) := by
  have eq {j : ℕ} (hj : j ≠ i) : bump a i t j = a j := if_neg hj
  have h₀ : bump a i t i = a i+t := if_pos rfl
  have hz (j : ℕ) (hj : j < i) : bump a i t j = 0 :=
    (eq hj.ne).trans (hl j hj)
  apply of_adj
  · intro j
    by_cases h : j=i
    · rw [h,h₀]; exact ht.le
    · rw [eq h]; exact ha.nn _
  · intro j hj
    rw [eq (by omega),ha.off j hj]
  · intro u v w huv hvw hu hw
    have hiu : i ≤ u := by
      by_contra! h
      exact (hz u h).not_gt hu
    rcases (hiu.trans huv).eq_or_lt with h|h
    · rw [← h,h₀]; exact ht
    · rw [eq h.ne']
      rw [eq (by omega : w ≠ i)] at hw
      rcases hiu.eq_or_lt with e|e
      · rcases hp with hp|hp
        · exact ha.interval h.le hvw hp hw
        · exact ha.interval (by omega) hvw hp hw
      · rw [eq e.ne'] at hu
        exact ha.interval huv hvw hu hw
  · intro j
    rcases lt_trichotomy j i with h|h|h
    · rw [hz j h,zero_mul]
      exact sq_nonneg _
    · rw [h,h₀,eq (by omega : i+2 ≠ i),eq (by omega : i+1 ≠ i)]
      exact hc
    · rw [eq h.ne',eq (by omega : j+2 ≠ i),eq (by omega : j+1 ≠ i)]
      exact ha.adj _

theorem edge_variations (ha : Row m a) (hp : 0 < a (i+1)) (hz : a i = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Row m (bump a i t) ∧ Row m (bump a (i+1) (-t)) := by
  have hl (j : ℕ) (hj : j < i+1) : a j = 0 := by
    by_contra he
    exact hz.not_gt (ha.interval (by omega : j ≤ i) (by omega)
      ((ha.nn _).lt_of_ne (Ne.symm he)) hp)
  have hi := ha.inside hp
  have hk : ∀ᶠ t : ℝ in 𝓝 0, (a i+t)*a (i+2) < a (i+1)^2 :=
    ((continuous_const.add continuous_id).mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simpa [hz] using pow_pos hp 2)
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 (a (i+1)) := Ioo_mem_nhdsGT hp
  filter_upwards [hh,hk.filter_mono nhdsWithin_le_nhds] with t ht hk
  refine ⟨changed ha (by omega) (fun j hj => hl j (by omega)) (Or.inr hp)
    (by rw [hz,zero_add]; exact ht.1) hk.le,
    changed ha hi hl (Or.inl hp) (by linarith [ht.2]) ?_⟩
  exact (mul_le_mul_of_nonneg_right (add_le_of_nonpos_right (neg_nonpos.mpr ht.1.le))
    (ha.nn _)).trans (ha.adj _)

private theorem slope {A c l u : ℝ} (hc : 0 < c) (h :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (x*c+t*A*l)*(y*c+t*A*u) ≤ x*y*(c+t*A*r)^2) :
    A*(y*l+x*u-2*x*y*r) ≤ 0 := by
  let p (t : ℝ) := c*(A*(y*l+x*u-2*x*y*r))+t*(A^2*(l*u-x*y*r^2))
  have hp : Continuous p := continuous_const.add (continuous_id.mul continuous_const)
  have hv : p 0 ≤ 0 := by
    apply le_of_tendsto (hp.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    filter_upwards [h,eventually_mem_nhdsWithin] with t he ht
    apply le_of_mul_le_mul_left _ (show 0 < t from ht)
    unfold p
    linarith only [he]
  simp only [p,zero_mul,add_zero] at hv
  exact nonpos_of_mul_nonpos_right hv hc

theorem edge_signs (h : Hit m n f g k r a b) (hf : Base m f)
    (hu : Universal m n f g k r) (hi : 0 < a (i+1)) (hz : a i=0)
    (he : k=i+1+j) (hr : r=x*y) (hx : mix f g a b k = x*mix f g a b (k+1))
    (hy : mix f g a b (k+2) = y*mix f g a b (k+1)) :
    0 ≤ y*(g*b) j+x*(g*b) (j+2)-2*x*y*(g*b) (j+1) ∧
    y*(g*b) (j+1)+x*(g*b) (j+3)-2*x*y*(g*b) (j+2) ≤ 0 := by
  have hl := h.left.inside hi
  have hv := edge_variations h.left hi hz
  constructor
  · apply nonneg_of_mul_nonneg_right _ (hf.pos _ hl)
    rw [← neg_nonpos,← neg_mul]
    apply slope h.mid
    filter_upwards [hv] with t ht
    have hh := hu _ _ ht.2 h.right
    rw [mix_bump _ _ _ _ _ (by omega : i+1 ≤ k),mix_bump _ _ _ _ _ (by omega : i+1 ≤ k+2),
        mix_bump _ _ _ _ _ (by omega : i+1 ≤ k+1),hx,hy,hr,
        show k-(i+1)=j by omega,show k+2-(i+1)=j+2 by omega,show k+1-(i+1)=j+1 by omega] at hh
    simpa only [neg_mul,mul_neg] using hh
  · apply nonpos_of_mul_nonpos_right _ (hf.pos i (by omega))
    apply slope h.mid
    filter_upwards [hv] with t ht
    have hh := hu _ _ ht.1 h.right
    rw [mix_bump _ _ _ _ _ (by omega : i ≤ k),mix_bump _ _ _ _ _ (by omega : i ≤ k+2),
        mix_bump _ _ _ _ _ (by omega : i ≤ k+1),hx,hy,hr,
        show k-i=j+1 by omega,show k+2-i=j+3 by omega,show k+1-i=j+2 by omega] at hh
    exact hh

end Patterns.Relative
