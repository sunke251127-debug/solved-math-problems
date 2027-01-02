import Patterns.AxisFlowRetention

/-!
# Simultaneous convexity and log concavity of a long row

Moving the two offsets inward decreases the sum but
increases the product. The same finite comparison works
at every slot count covered by the interlacing estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem tier_decreasing (m : Model Z) (hp : 1 ≤ p) (ha : Room p R n i b)
    (hs : s ≤ R) (hab : a ≤ b) : tier m p n i b s ≤ tier m p n i a s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  exact tier_mono m hp ha (by omega)

theorem deep_balance_unit (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (hb : DeepRoom p R n i (b+1)) (hs : s ≤ R) (hab : a ≤ b) :
    tier m p n i (a+1) s + tier m p n i b s ≤
      tier m p n i a s + tier m p n i (b+1) s ∧
    tier m p n i a s * tier m p n i (b+1) s ≤
      tier m p n i (a+1) s * tier m p n i b s := by
  have hp' : 1 ≤ p := by omega
  have ha := hb.earlier (by omega : a+1 ≤ b+1)
  cases s with
  | zero =>
    simp [deep_mass m hb,deep_mass m ha,deep_mass m (ha.earlier (Nat.le_succ _)),
      deep_mass m (hb.earlier (Nat.le_succ _))]
  | succ s =>
    have hs' : s ≤ R := by omega
    have hu := tier_decreasing m hp' hb.basic hs' (by omega : a+1 ≤ b+1)
    have ht := (deep_offset_bounds m hp hr hi (a:=a+1) (d:=b-a)
      (hb.earlier (by omega)) hs').1
    rw [show a+1+(b-a)=b+1 by omega] at ht
    have hl : freeMean (tier m p n i (b+1)) s ≤ freeMean (tier m p n i (a+1)) s := by
      linarith only [ht,Nat.cast_nonneg (α:=ℝ) (b-a)]
    have hf := deep_pos m hp' hb (show s ≤ 2*R by omega)
    have hg := deep_pos m hp' ha (show s ≤ 2*R by omega)
    rw [freeMean,freeMean,div_le_div_iff₀ hf hg,firstMoment,firstMoment] at hl
    rw [tier_pascal m p n i a s ha.le,tier_pascal m p n i b s hb.le]
    constructor
    · linarith only [hu]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s+1 by positivity)
    linarith only [hl]

theorem balance_unit (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (hb : Room p R n i (b+1)) (hs : s ≤ R) (hab : a ≤ b) :
    tier m p n i (a+1) s + tier m p n i b s ≤
      tier m p n i a s + tier m p n i (b+1) s ∧
    tier m p n i a s * tier m p n i (b+1) s ≤
      tier m p n i (a+1) s * tier m p n i b s :=
  deep_balance_unit m (by omega) hr hi (hb.deep hp) hs hab

theorem deep_balance (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (hb : DeepRoom p R n i (b+d)) (hs : s ≤ R) (hab : a+d ≤ b) :
    tier m p n i (a+d) s + tier m p n i b s ≤
      tier m p n i a s + tier m p n i (b+d) s ∧
    tier m p n i a s * tier m p n i (b+d) s ≤
      tier m p n i (a+d) s * tier m p n i b s := by
  induction d generalizing a with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ d ih =>
    obtain ⟨h₁,h₂⟩ := deep_balance_unit m hp hr hi (b:=b+d) hb hs (by omega : a ≤ b+d)
    obtain ⟨h₃,h₄⟩ := ih (a:=a+1) (hb.earlier (by omega)) (by omega)
    rw [show a+(d+1)=a+1+d by omega]
    exact ⟨h₃.trans h₁,h₂.trans h₄⟩

theorem balance (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (hb : Room p R n i (b+d)) (hs : s ≤ R) (hab : a+d ≤ b) :
    tier m p n i (a+d) s + tier m p n i b s ≤
      tier m p n i a s + tier m p n i (b+d) s ∧
    tier m p n i a s * tier m p n i (b+d) s ≤
      tier m p n i (a+d) s * tier m p n i b s :=
  deep_balance m (by omega) hr hi (hb.deep hp) hs hab

end Patterns.Weighted.AxisFlow
