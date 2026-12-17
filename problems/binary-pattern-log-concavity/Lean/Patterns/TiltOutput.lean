import Patterns.TiltCriterion

/-! Arbitrary output references. Relative log-concavity means
ordinary log-concavity of the coordinatewise quotient, with zeros
off the output interval. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {m n k : ℕ} {f g h a b : Coeffs}

/-- The forward condition alone forces strict log-concavity. -/
theorem Forward.strict (h : Forward m f) (hf : Base m f) (hk : k+1 ≤ m) :
    f k*f (k+2) < f (k+1)^2 := by
  suffices ∀ i d, i+1+d=m → f i*f (i+2) < f (i+1)^2 from this k (m-(k+1)) (by omega)
  intro i d
  induction d generalizing i with
  | zero =>
    intro he
    rw [hf.off _ (by omega : m < i+2),mul_zero]
    exact pow_pos (hf.pos _ (by omega)) _
  | succ d ih =>
    intro he
    have hi := h i (by omega)
    unfold curve at hi
    have hp := mul_pos (hf.pos i (by omega)) (sub_pos.mpr (ih (i+1) (by omega)))
    exact sub_pos.mp (pos_of_mul_pos_right (hp.trans_le (sub_nonneg.mp hi)) (hf.nn _))

theorem ref_of_curves (hf : Base m f) (h : Forward m f) (hr : Forward m (rev m f)) :
    Ref m f := by
  have hh : Row m f := by
    apply of_adj hf.nn hf.off
    · intro i j k _ hj _ hk
      exact hf.pos _ (hj.trans (le_of_not_gt fun hn => (hf.off k hn).not_gt hk))
    · intro i
      rcases le_or_gt (i+1) m with he|he
      · exact (h.strict hf he).le
      · rw [hf.off _ (by omega : m < i+2),mul_zero]
        exact sq_nonneg _
  exact { toBase := hf, nn := hh.nn, cross := hh.cross, up := h, down := hr }

theorem Base.conv (hf : Base m f) (hg : Base n g) : Base (m+n) (convolve f g) := by
  constructor
  · intro i hi
    apply (convolve_pos_iff hf.nn hg.nn).mpr
    exact ⟨min i m,i-min i m,by omega,hf.pos _ (by omega),hg.pos _ (by omega)⟩
  · intro i hi
    apply le_antisymm _ (convolve_nn hf.nn hg.nn i)
    by_contra! hp
    obtain ⟨u,v,he,hu,hv⟩ := (convolve_pos_iff hf.nn hg.nn).mp hp
    rcases le_or_gt u m with h|h
    · exact (hg.off _ (by omega : n < v)).not_gt hv
    · exact (hf.off u h).not_gt hu

theorem quotient_iff (hh : Base m h) (ha : ∀ i, 0 ≤ a i) (hi : IntervalRow a) :
    Row m (a/h) ↔ ∀ k, k+2 ≤ m → a k * a (k+2) ≤ ratio h k * a (k+1)^2 := by
  have test (k : ℕ) (hk : k+2 ≤ m) :
      (a/h) k*(a/h) (k+2) ≤ (a/h) (k+1)^2 ↔
        a k*a (k+2) ≤ ratio h k * a (k+1)^2 := by
    have h₀ := hh.pos k (by omega)
    have h₁ := hh.pos (k+1) (by omega)
    have h₂ := hh.pos _ hk
    simp only [Pi.div_apply,ratio]
    field_simp
  refine ⟨fun hp k hk => (test k hk).mp (hp.adj k),?_⟩
  intro hp
  apply of_adj (a := a/h) (fun i => div_nonneg (ha _) (hh.nn _))
    (fun i h => by simp [hh.off i h])
  · intro i j k hl hu hv hw
    have hk : k ≤ m := by
      by_contra! hk
      simp [hh.off _ hk] at hw
    rw [Pi.div_apply,lt_div_iff₀ (hh.pos _ (by omega : i ≤ m)),zero_mul] at hv
    rw [Pi.div_apply,lt_div_iff₀ (hh.pos _ hk),zero_mul] at hw
    exact div_pos (hi hl hu hv hw) (hh.pos _ (by omega))
  · intro k
    rcases le_or_gt (k+2) m with hv|hv
    · exact (test _ hv).mpr (hp _ hv)
    · rw [show (a/h) (k+2) = 0 by simp [hh.off _ hv],mul_zero]
      exact sq_nonneg _

def Compatible (m n : ℕ) (f g h : Coeffs) : Prop :=
  ∀ a b, Row m a → Row n b → Row (m+n) (mix f g a b / h)

def Closed (m n : ℕ) (f g : Coeffs) := Compatible m n f g (convolve f g)

theorem compatible_iff_all (hf : Base m f) (hg : Base n g) (hh : Base (m+n) h) :
    Compatible m n f g h ↔ ∀ k, k+2 ≤ m+n → Universal m n f g k (ratio h k) := by
  have hr (a b : Coeffs) (ha : Row m a) (hb : Row n b) :=
    quotient_iff hh (mix_nn hf hg ha hb) (mix_interval hf hg ha hb)
  exact ⟨fun H k hk a b ha hb => (hr _ _ ha hb).mp (H _ _ ha hb) k hk,
    fun H a b ha hb => (hr _ _ ha hb).mpr fun k hk => H k hk _ _ ha hb⟩

theorem Base.ratio_pos (hh : Base m h) (hk : k+2 ≤ m) : 0 < ratio h k :=
  div_pos (mul_pos (hh.pos _ (by omega)) (hh.pos _ hk)) (pow_pos (hh.pos _ (by omega)) _)

theorem compatible_iff (hf : Ref m f) (hg : Ref n g) (hh : Base (m+n) h) :
    Compatible m n f g h ↔ ∀ k, k+2 ≤ m+n → Test f g k (ratio h k) := by
  rw [compatible_iff_all hf.toBase hg.toBase hh]
  exact forall_congr' fun _ => forall_congr' fun hk =>
    universal_iff_test hf hg (hh.ratio_pos hk).le

/-- The output reference is the ordinary convolution of the input references. -/
theorem closed_iff (hf : Ref m f) (hg : Ref n g) :
    Closed m n f g ↔ ∀ k, k+2 ≤ m+n → Test f g k (ratio (convolve f g) k) :=
  compatible_iff hf hg (hf.toBase.conv hg.toBase)

theorem Closed.swap (H : Closed m n f g) : Closed n m g f := by
  intro b a hb ha
  rw [mix_comm,Length.comm g f,add_comm]
  exact H _ _ ha hb

end Patterns.Relative
