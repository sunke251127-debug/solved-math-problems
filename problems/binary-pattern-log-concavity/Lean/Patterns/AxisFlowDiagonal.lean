import Patterns.AxisFlowCharge

/-!
# The diagonal comparison with a strict finite-length margin

For center index i+1 and center binomial order s+1, change the
two neighboring binomial orders to s+1. In addition to the
usual factorial ratio this saves a fraction p/(8n).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem room_pos (hp : 1 ≤ p) (hr : 1 ≤ R) (ha : Room p R n i a) : 0 < n := by
  have := ha.reserve hp
  omega

theorem deep_relative_gain (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i+1 ≤ R)
    (ha : DeepRoom p R n (i+2) a) (hs : s+1 ≤ R) :
    freeMean (tier m p n (i+2) a) (s+1) <
      (1-(p:ℝ)/(8*n))*freeMean (tier m p n i a) s := by
  have hn := room_pos (by omega : 1 ≤ p) hr ha.basic
  have hl := deep_gain m hp hr hi ha hs
  have hu := deep_tier_upper m hp hr (by omega : i ≤ R) (ha.fewer (by omega)) (by omega : s ≤ R)
  have hw := mul_le_mul_of_nonneg_left hu (show 0 ≤ (p:ℝ)/(8*n) by positivity)
  have he : (p:ℝ)/(8*n)*n = p/8 := by field_simp
  rw [he] at hw
  linarith only [hl,hw]

theorem relative_gain (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i+1 ≤ R)
    (ha : Room p R n (i+2) a) (hs : s+1 ≤ R) :
    freeMean (tier m p n (i+2) a) (s+1) <
      (1-(p:ℝ)/(8*n))*freeMean (tier m p n i a) s :=
  deep_relative_gain m (by omega) hr hi (ha.deep hp) hs

theorem deep_diagonal (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i+1 ≤ R)
    (ha : DeepRoom p R n (i+2) a) (hs : s+1 ≤ R) :
    ((s:ℝ)+2)*row m p s n i a*row m p (s+2) n (i+2) a <
    ((s:ℝ)+1)*(1-(p:ℝ)/(8*n))*row m p (s+1) n i a*row m p (s+1) n (i+2) a := by
  have hp' : 1 ≤ p := by omega
  have hb := ha.fewer (by omega : i ≤ i+2)
  have hf := deep_pos m hp' hb (show s ≤ 2*R by omega)
  have hg := deep_pos m hp' ha (show s+1 ≤ 2*R by omega)
  have hh := mul_lt_mul_of_pos_right (deep_relative_gain m hp hr hi ha hs) (mul_pos hf hg)
  rw [show freeMean (tier m p n (i+2) a) (s+1) *
      (tier m p n i a s*tier m p n (i+2) a (s+1)) =
      tier m p n i a s * firstMoment (tier m p n (i+2) a) (s+1) by
        rw [mul_left_comm,mean_mul hg],mul_assoc (1-(p:ℝ)/(8*n)),← mul_assoc
          (freeMean (tier m p n i a) s),mean_mul hf] at hh
  simp only [firstMoment,tier,Nat.cast_add,Nat.cast_one] at hh
  linarith only [hh]

theorem diagonal (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i+1 ≤ R)
    (ha : Room p R n (i+2) a) (hs : s+1 ≤ R) :
    ((s:ℝ)+2)*row m p s n i a*row m p (s+2) n (i+2) a <
    ((s:ℝ)+1)*(1-(p:ℝ)/(8*n))*row m p (s+1) n i a*row m p (s+1) n (i+2) a :=
  deep_diagonal m (by omega) hr hi (ha.deep hp) hs

end Patterns.Weighted.AxisFlow
