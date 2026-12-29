import Patterns.AxisFlowInterlace

/-!
# Ratio order of adjacent slot counts

The mean comparison at one lower binomial order determines
a two-by-two minor by Pascal's identity. Multiplicative order
then extends to any two offsets within the length reserve.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem deep_minor_unit (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : i ≤ R) (ha : DeepRoom p R n (i+1) (a+1)) (hs : s ≤ R) :
    tier m p n i a s * tier m p n (i+1) (a+1) s ≤
    tier m p n (i+1) a s * tier m p n i (a+1) s := by
  have hp' : 1 ≤ p := by omega
  have hb := ha.fewer (by omega : i ≤ i+1)
  cases s with
  | zero =>
    rw [deep_mass m (hb.earlier (by omega : a ≤ a+1)),deep_mass m ha,
      deep_mass m (ha.earlier (by omega : a ≤ a+1)),deep_mass m hb,mul_comm]
  | succ s =>
    have hf := deep_pos m hp' ha (show s ≤ 2*R by omega)
    have hg := deep_pos m hp' hb (show s ≤ 2*R by omega)
    have hh := ((deep_interlace m hp hr hi n).2.bounds hp' ha (by omega : s ≤ R)).2
    rw [freeMean,freeMean,div_le_div_iff₀ hf hg,firstMoment,firstMoment] at hh
    rw [tier_pascal m p n i a s ha.le,tier_pascal m p n (i+1) a s ha.le]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s+1 by positivity)
    linarith only [hh]

theorem minor_unit (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : i ≤ R) (ha : Room p R n (i+1) (a+1)) (hs : s ≤ R) :
    tier m p n i a s * tier m p n (i+1) (a+1) s ≤
    tier m p n (i+1) a s * tier m p n i (a+1) s :=
  deep_minor_unit m (by omega) hr hi (ha.deep hp) hs

theorem deep_minor_order (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (hi : i ≤ R) (ha : DeepRoom p R n (i+1) b) (hs : s ≤ R) (hab : a ≤ b) :
    tier m p n i a s * tier m p n (i+1) b s ≤
    tier m p n (i+1) a s * tier m p n i b s := by
  have hp' : 1 ≤ p := by omega
  have h (j : ℕ) (hj : j ≤ b) : 0 < tier m p n i j s :=
    deep_pos m hp' ((ha.earlier hj).fewer (by omega)) (by omega)
  suffices tier m p n (i+1) b s / tier m p n i b s ≤
      tier m p n (i+1) a s / tier m p n i a s by
    rw [div_le_div_iff₀ (h b le_rfl) (h a hab),mul_comm] at this
    exact this
  clear h
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have hb := ha.earlier (by omega : b ≤ b+1)
    apply le_trans _ (ih hb)
    rw [div_le_div_iff₀ (deep_pos m hp' (ha.fewer (by omega : i ≤ i+1)) (by omega : s ≤ 2*R))
      (deep_pos m hp' (hb.fewer (by omega : i ≤ i+1)) (by omega : s ≤ 2*R)),mul_comm]
    exact deep_minor_unit m hp hr hi ha hs

theorem minor_order (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hi : i ≤ R) (ha : Room p R n (i+1) b) (hs : s ≤ R) (hab : a ≤ b) :
    tier m p n i a s * tier m p n (i+1) b s ≤
    tier m p n (i+1) a s * tier m p n i b s :=
  deep_minor_order m (by omega) hr hi (ha.deep hp) hs hab

end Patterns.Weighted.AxisFlow
