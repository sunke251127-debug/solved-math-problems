import Patterns.TiltTail

/-! Localizing a possibly infinite sequence to a completed finite
prefix. All convolutions are coefficientwise finite, with no analytic
growth or summability assumptions. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {f g h a b : Coeffs} {k m n : ℕ} {r : ℝ}

structure LogRow (a : Coeffs) : Prop where
  nn : ∀ i, 0 ≤ a i
  interval : IntervalRow a
  adj : ∀ i, a i*a (i+2) ≤ a (i+1)^2

def clip (m : ℕ) (a : Coeffs) (i : ℕ) := if i ≤ m then a i else 0

theorem LogRow.clip (ha : LogRow a) (m : ℕ) : Row m (Relative.clip m a) := by
  have he (i : ℕ) (hi : i ≤ m) : Relative.clip m a i=a i := if_pos hi
  have ho (i : ℕ) (hi : m < i) : Relative.clip m a i=0 := if_neg hi.not_ge
  refine of_adj (fun i => ?_) ho ?_ ?_
  · unfold Relative.clip
    split
    · exact ha.nn _
    · exact le_rfl
  · intro i j k hl hu hv hw
    have hk : k ≤ m := le_of_not_gt fun hn => (ho k hn).not_gt hw
    rw [he i (by omega)] at hv
    rw [he k hk] at hw
    rw [he j (by omega)]
    exact ha.interval hl hu hv hw
  · intro i
    rcases le_or_gt (i+2) m with hi|hi
    · rw [he (i+2) hi,he i (by omega),he (i+1) (by omega)]
      exact ha.adj _
    · rw [ho _ hi,mul_zero]
      exact sq_nonneg _

theorem Row.logRow (ha : Row m a) : LogRow a := ⟨ha.nn,ha.interval,ha.adj⟩

def GlobalBound (f g : Coeffs) (k : ℕ) (r : ℝ) : Prop :=
  ∀ a b, LogRow a → LogRow b → mix f g a b k * mix f g a b (k+2) ≤ r*mix f g a b (k+1)^2

def GlobalCompatible (f g h : Coeffs) : Prop :=
  ∀ a b, LogRow a → LogRow b → LogRow (mix f g a b / h)

def GlobalClosed (f g : Coeffs) := GlobalCompatible f g (convolve f g)

theorem geometric_row {t : ℝ} (ht : 0 < t) : LogRow (fun i => t^i) := by
  refine ⟨fun i => (pow_pos ht _).le,fun _ _ _ _ _ _ _ => pow_pos ht _,?_⟩
  intro i
  rw [← pow_add,← pow_mul,show i+(i+2)=(i+1)*2 by omega]

theorem GlobalBound.test (h : GlobalBound f g k r) : Test f g k r := by
  intro t ht
  simpa [poly,mix,convolve] using h _ _ (geometric_row ht) (geometric_row zero_lt_one)

theorem poly_agree {F G : Coeffs} (hf : ∀ i ≤ k, F i=f i)
    (hg : ∀ i ≤ k, G i=g i) (t : ℝ) : poly F G t k = poly f g t k := by
  unfold poly convolve
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [hf i (by omega),hg (k-i) (by omega)]

theorem global_iff_test (hf : InfiniteRef f) (hg : InfiniteRef g) (hr : 0 ≤ r) :
    GlobalBound f g k r ↔ Test f g k r := by
  refine ⟨fun h => h.test,?_⟩
  intro h a b ha hb
  obtain ⟨m,hm,F,hF,he⟩ := hf.complete k
  obtain ⟨n,hn,G,hG,hd⟩ := hg.complete k
  have hp (i : ℕ) (hi : i ≤ k+2) (t : ℝ) : poly F G t i=poly f g t i :=
    poly_agree (fun j hj => he j (hj.trans hi)) (fun j hj => hd j (hj.trans hi)) _
  have ht : Test F G k r := by
    intro t hv
    rw [hp k (by omega),hp (k+2) le_rfl,hp (k+1) (by omega)]
    exact h t hv
  have em (i : ℕ) (hi : i ≤ k+2) :
      mix F G (clip m a) (clip n b) i=mix f g a b i := by
    unfold mix convolve
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    simp only [Pi.mul_apply,clip,if_pos (by omega : j ≤ m),if_pos (by omega : i-j ≤ n),
      he j (by omega),hd (i-j) (by omega)]
  have hh := (universal_iff_test hF hG hr).mpr ht _ _ (ha.clip m) (hb.clip n)
  rwa [em k (by omega),em (k+2) le_rfl,em (k+1) (by omega)] at hh

theorem positive_conv (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) (i : ℕ) :
    0 < convolve f g i :=
  (convolve_pos_iff (fun j => (hf j).le) (fun j => (hg j).le)).mpr
    ⟨i,0,rfl,hf i,hg 0⟩

private theorem global_quotient (hf : InfiniteRef f) (hg : InfiniteRef g) (hh : ∀ i, 0 < h i)
    (ha : LogRow a) (hb : LogRow b) :
    LogRow (mix f g a b/h) ↔ ∀ k, mix f g a b k * mix f g a b (k+2) ≤
      ratio h k * mix f g a b (k+1)^2 := by
  have h₁ (i : ℕ) := mul_nonneg (hf.pos i).le (ha.nn i)
  have h₂ (i : ℕ) := mul_nonneg (hg.pos i).le (hb.nn i)
  have hh' {u v : Coeffs} (hu : ∀ i, 0 < u i) (hv : LogRow v) : IntervalRow (u*v) := by
    intro i j l hl hr hi hk
    exact mul_pos (hu _) (hv.interval hl hr ((mul_pos_iff_of_pos_left (hu _)).mp hi)
      ((mul_pos_iff_of_pos_left (hu _)).mp hk))
  have him : IntervalRow (mix f g a b) :=
    convolve_interval h₁ h₂ (hh' hf.pos ha) (hh' hg.pos hb)
  have he (k : ℕ) :
      (mix f g a b/h) k * (mix f g a b/h) (k+2) ≤ (mix f g a b/h) (k+1)^2 ↔
        mix f g a b k * mix f g a b (k+2) ≤ ratio h k * mix f g a b (k+1)^2 := by
    have h₀ := hh k
    have h₁ := hh (k+1)
    have h₂ := hh (k+2)
    simp only [Pi.div_apply,ratio]
    field_simp
  refine ⟨fun H k => (he _).mp (H.adj k),fun H =>
    ⟨fun i => div_nonneg (convolve_nn h₁ h₂ i) (hh i).le,?_,fun i => (he _).mpr (H i)⟩⟩
  intro i j k hl hr hi hk
  exact div_pos (him hl hr ((div_pos_iff_of_pos_right (hh _)).mp hi)
    ((div_pos_iff_of_pos_right (hh _)).mp hk)) (hh _)

theorem global_compatible_iff (hf : InfiniteRef f) (hg : InfiniteRef g) (hh : ∀ i, 0 < h i) :
    GlobalCompatible f g h ↔ ∀ k, Test f g k (ratio h k) := by
  have he (k : ℕ) : 0 ≤ ratio h k := div_nonneg
    (mul_nonneg (hh _).le (hh _).le) (sq_nonneg _)
  constructor
  · intro H k
    apply GlobalBound.test
    exact fun _ _ ha hb => (global_quotient hf hg hh ha hb).mp (H _ _ ha hb) _
  · intro H a b ha hb
    exact (global_quotient hf hg hh ha hb).mpr fun k =>
      (global_iff_test hf hg (he k)).mpr (H k) _ _ ha hb

theorem global_closed_iff (hf : InfiniteRef f) (hg : InfiniteRef g) :
    GlobalClosed f g ↔ ∀ k, Test f g k (ratio (convolve f g) k) :=
  global_compatible_iff hf hg (positive_conv hf.pos hg.pos)

end Patterns.Relative
