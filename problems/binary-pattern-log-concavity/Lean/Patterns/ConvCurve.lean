import Patterns.ConvSecant

/-! A finite induction for the two monotonicities in the transport array.
The two weights in the induction encode interlacing tails. -/

noncomputable section
namespace Patterns.Conv

def mix (x m p : ℝ) : ℝ := (1-x)*m + x*p

def curve (r t : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => stop r t 0 k
  | i+1, k => mix (go r t (i+1) k) (stop r t (i+1) k) (curve r t i (k+1))

private theorem mix_step {a b x y m u v p q : ℝ}
    (h1 : b*y ≤ a) (h2 : a*x ≤ b*y) (hu : m ≤ u) (hv : m ≤ v)
    (h : a*x*p + (b*y-a*x)*v ≤ b*y*q) :
    a*mix x m p+(b-a)*u ≤ b*mix y u q := by
  unfold mix
  linarith only [h, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h2)]

namespace Geometry

variable {n i k : ℕ} {r t : ℕ → ℝ} (g : Geometry n r t)
include g

theorem curve_right (hi : i < n) : curve r t i n = 1 / r n := by
  cases i with
  | zero => exact g.stop_right hi
  | succ i => simp only [curve, mix, g.go_right, g.stop_right hi, sub_zero, one_mul,
      zero_mul, add_zero]

theorem curve_pos (hik : i < k) (hk : k ≤ n) : 0 < curve r t i k := by
  induction i generalizing k with
  | zero => exact g.stop_pos hik hk
  | succ i ih =>
    rcases hk.eq_or_lt with he|he
    · subst k
      rw [g.curve_right hik]
      exact one_div_pos.mpr (g.rpos (by omega) le_rfl)
    have hx := g.go_mem hik hk
    rw [curve, mix]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hx.2) (g.stop_pos hik hk))
      (mul_nonneg hx.1 (ih (show i < k+1 by omega) (by omega)).le)

private theorem fst_aux (hik : i+1 < k) (hk : k ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hy : b * go r t (i+1) k ≤ a) :
    a * curve r t i k + (b-a) * stop r t (i+1) k ≤ b * curve r t (i+1) k := by
  induction i generalizing k a b with
  | zero =>
    rcases hk.eq_or_lt with he|he
    · subst k
      rw [g.curve_right hik, g.curve_right (by omega), g.stop_right hik]
      exact le_of_eq (by ring)
    have h1 := g.stop_fst (Nat.zero_lt_succ 0) hik hk
    have h2 := g.stop_snd (show 0 < k by omega) (Nat.lt_succ_self k) he
    have hx := mul_nonneg (ha.trans hab) (g.go_mem hik hk).1
    rw [curve, curve, curve, mix]
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left h2 hx]
  | succ i ih =>
    rcases hk.eq_or_lt with he|he
    · subst k
      rw [g.curve_right hik, g.curve_right (by omega), g.stop_right hik]
      exact le_of_eq (by ring)
    have hik' : i+1 < k := by omega
    have hx := (g.go_mem hik' hk).1
    have hab' := mul_le_mul hab (g.go_fst (Nat.lt_succ_self _) hik hk) hx (ha.trans hab)
    have hbound := mul_le_mul hy (g.go_snd hik' (Nat.lt_succ_self _) he)
      (g.go_mem (show i+1 < k+1 by omega) he).1 ha
    have hi := ih (show i+1 < k+1 by omega) he (mul_nonneg ha hx) hab' hbound
    rw [curve, curve]
    exact mix_step hy hab' (g.stop_fst (Nat.lt_succ_self _) hik hk)
      (g.stop_snd hik' (Nat.lt_succ_self _) he) hi

private theorem snd_aux (hik : i < k) (hk : k < n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hy : b * go r t i k ≤ a) :
    b * curve r t i k ≤ a * curve r t i (k+1) + (b-a) * stop r t i k := by
  induction i generalizing k a b with
  | zero =>
    rw [curve, curve]
    linarith only [mul_le_mul_of_nonneg_left (g.stop_snd hik (Nat.lt_succ_self _) hk) ha]
  | succ i ih =>
    rcases (show k+1 ≤ n by omega).eq_or_lt with he|he
    · have h := g.stop_snd hik hk le_rfl
      rw [g.stop_right (by omega)] at h
      rw [he, g.curve_right (by omega), curve, mix, he, g.curve_right (by omega)]
      linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hy)]
    have hik' : i+1 < k+1 := by omega
    have hx := (g.go_mem hik' he.le).1
    have hab' := mul_le_mul hab (g.go_snd hik (Nat.lt_succ_self _) hk) hx (ha.trans hab)
    have hbound := mul_le_mul hy (g.go_fst (Nat.lt_succ_self i) hik' he.le)
      (g.go_mem (show i < k+1 by omega) he.le).1 ha
    have hi := ih (show i < k+1 by omega) he (mul_nonneg ha hx) hab' hbound
    have h1 := g.stop_snd hik (Nat.lt_succ_self _) hk
    have h2 := g.stop_fst (Nat.lt_succ_self i) hik' he.le
    rw [curve, curve, mix, mix]
    linarith only [hi, mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab')]

theorem curve_fst (hik : i+1 < k) (hk : k ≤ n) : curve r t i k ≤ curve r t (i+1) k := by
  simpa using g.fst_aux hik hk (a := 1) zero_le_one le_rfl
    (by simpa using (g.go_mem hik hk).2.le)

theorem curve_snd (hik : i < k) (hk : k < n) : curve r t i k ≤ curve r t i (k+1) := by
  simpa using g.snd_aux hik hk (a := 1) zero_le_one le_rfl
    (by simpa using (g.go_mem hik hk.le).2.le)

theorem curve_eq (hik : i < k) (hk : k ≤ n) :
    r k * t i * curve r t i k - r i * t k * curve r t (i-1) (k+1) = t i - t k := by
  have hden := g.det_pos hik hk
  have hu := g.rpos (show 0 < k by omega) hk
  have ht := g.tpos (show i < n by omega)
  have e : curve r t i k = mix (go r t i k) (stop r t i k) (curve r t (i-1) (k+1)) := by
    cases i with
    | zero => simp only [curve, mix, g.go_left, sub_zero, one_mul, zero_mul, add_zero]
    | succ i => rfl
  rw [e, mix, go, stop]
  field_simp
  unfold det
  ring

end Geometry
end Patterns.Conv
