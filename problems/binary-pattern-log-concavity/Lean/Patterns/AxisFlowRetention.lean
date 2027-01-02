import Patterns.AxisFlowInterlace

/-!
# Mass retained after a single step

Telescoping the Pascal differences towards the shorter
length costs at most the step times the initial mass at
the preceding order. The reserve converts this loss to a
uniform fraction, independently of both weights.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem tier_mono (m : Model Z) (hp : 1 ≤ p) (ha : Room p R n i (a+d))
    (hs : s ≤ 2*R) : tier m p n i (a+d) s ≤ tier m p n i a s := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hb := ha.earlier (by omega : a+d ≤ a+(d+1))
    apply le_trans _ (ih hb)
    cases s with
    | zero => simp [tier_mass m ha,tier_mass m hb]
    | succ s =>
      rw [tier_pascal m p n i (a+d) s ha.le]
      exact le_add_of_nonneg_right (tier_pos m hp ha (by omega)).le

theorem tier_cost (m : Model Z) (hp : 1 ≤ p) (ha : Room p R n i (a+d))
    (hs : s ≤ 2*R) :
    tier m p n i a (s+1) - tier m p n i (a+d) (s+1) ≤ (d:ℝ)*tier m p n i a s := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hl := ih (ha.earlier (by omega : a+d ≤ a+(d+1)))
    have hu := tier_mono m hp ha hs
    simp only [Nat.succ_eq_add_one,← Nat.add_assoc] at hu ⊢
    rw [tier_pascal m p n i (a+d) s ha.le] at hl
    rw [Nat.cast_succ]
    linarith only [hl,hu]

theorem deep_retained_mass (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : DeepRoom p R n i (a+d)) (hs : s ≤ R) (hd : d ≤ p) :
    3*tier m p n i a s ≤ 7*tier m p n i (a+d) s := by
  have hp' : 1 ≤ p := by omega
  have hb := ha.earlier (by omega : a ≤ a+d)
  have hf := deep_pos m hp' hb (show s ≤ 2*R by omega)
  cases s with
  | zero =>
    rw [deep_mass m ha,deep_mass m hb]
    rw [deep_mass m hb] at hf
    linarith
  | succ s =>
    have hc := tier_cost m hp' ha.basic (show s ≤ 2*R by omega)
    have hl := ((deep_interlace m hp hr hi n).1 hb (by omega : s ≤ R)).1
    have ht := deep_pos m hp' hb (show s ≤ 2*R by omega)
    have hu := mul_le_mul_of_nonneg_right hl ht.le
    rw [mean_mul ht,firstMoment] at hu
    have hh : 7*(d:ℝ)*((s:ℝ)+1) ≤ 4*R*(2*((max p 4:ℕ):ℝ)-1) := by
      have hh' : (s:ℝ)+1 ≤ R := by exact_mod_cast hs
      have hh'' : (d:ℝ) ≤ p := by exact_mod_cast hd
      linarith only [mul_le_mul hh'' hh' (by positivity) (Nat.cast_nonneg _),
        deep_floor p R]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < s+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh ht.le,
      mul_le_mul_of_nonneg_right hc (show 0 ≤ (s:ℝ)+1 by positivity),hu]

theorem retained_mass (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n i (a+d)) (hs : s ≤ R) (hd : d ≤ p) :
    3*tier m p n i a s ≤ 7*tier m p n i (a+d) s :=
  deep_retained_mass m (by omega) hr hi (ha.deep hp) hs hd

end Patterns.Weighted.AxisFlow
