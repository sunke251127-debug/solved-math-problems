import Patterns.AxisFlowDefect
import Patterns.AxisFlowDeepInduction

/-!
# Uniform lattice displacement at every available binomial order

At order zero all masses agree. At higher orders the Pascal
defect is bounded by the core estimates from the previous order.
Iteration works without moving beyond the common reserve.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem DeepCore.single (h : DeepCore m p R n i) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : DeepRoom p R n i (a+1)) (hs : s ≤ R) :
    11/12 ≤ freeMean (tier m p n i a) s - freeMean (tier m p n i (a+1)) s ∧
    freeMean (tier m p n i a) s - freeMean (tier m p n i (a+1)) s ≤ 1 := by
  have hp' : 1 ≤ p := by omega
  have hb := ha.earlier (by omega : a ≤ a+1)
  cases s with
  | zero =>
    have hz : tier m p n i a 0 = tier m p n i (a+1) 0 := by
      rw [deep_mass m hb,deep_mass m ha]
    have ht := deep_pos m hp' ha (Nat.zero_le _)
    have he : freeMean (tier m p n i a) 0 - freeMean (tier m p n i (a+1)) 0 = 1 := by
      simp only [freeMean,firstMoment,Nat.cast_zero,zero_add,one_mul,
        tier_pascal m p n i a 0 ha.le,hz,add_div,div_self ht.ne']
      ring
    rw [he]
    norm_num
  | succ s =>
    obtain ⟨hl,hn,hc⟩ := h ha (by omega : s ≤ R)
    have hu : (s:ℝ)+1 ≤ R := by exact_mod_cast hs
    have hi' : (i:ℝ) ≤ R := by exact_mod_cast hi
    have hv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hi' (sq_nonneg (p:ℝ))) (by norm_num : (0:ℝ) ≤ 4)
    have hm : (4:ℝ) ≤ ((max p 4:ℕ):ℝ) := by exact_mod_cast le_max_right p 4
    have hx : (p:ℝ) ≤ ((max p 4:ℕ):ℝ) := by exact_mod_cast le_max_left p 4
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2)
        (Nat.cast_nonneg (α:=ℝ) R)) (by norm_num : (0:ℝ) ≤ 4)
    exact shift_range hm (by exact_mod_cast hr) (by positivity) hu
      hl hn (hc.trans (hv.trans hh))
      (pascal_defect (deep_pos m hp' hb (by omega)) (deep_pos m hp' ha (by omega))
        (deep_pos m hp' ha (by omega)) (tier_pascal m p n i a s ha.le)
        (tier_pascal m p n i a (s+1) ha.le))

theorem Core.single (h : Core m p R n i) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n i (a+1)) (hs : s ≤ R) :
    11/12 ≤ freeMean (tier m p n i a) s - freeMean (tier m p n i (a+1)) s ∧
    freeMean (tier m p n i a) s - freeMean (tier m p n i (a+1)) s ≤ 1 :=
  DeepCore.single (h.deep hp) (by omega) hr hi (ha.deep hp) hs

theorem DeepCore.translate (h : DeepCore m p R n i) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : DeepRoom p R n i (a+d)) (hs : s ≤ R) :
    11/12*d ≤ freeMean (tier m p n i a) s - freeMean (tier m p n i (a+d)) s ∧
    freeMean (tier m p n i a) s - freeMean (tier m p n i (a+d)) s ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨hl,hu⟩ := ih (ha.earlier (by omega : a+d ≤ a+(d+1)))
    obtain ⟨hl',hu'⟩ := h.single hp hr hi (a:=a+d) ha hs
    rw [Nat.cast_succ,← Nat.add_assoc]
    constructor <;> linarith

theorem Core.translate (h : Core m p R n i) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n i (a+d)) (hs : s ≤ R) :
    11/12*d ≤ freeMean (tier m p n i a) s - freeMean (tier m p n i (a+d)) s ∧
    freeMean (tier m p n i a) s - freeMean (tier m p n i (a+d)) s ≤ d :=
  DeepCore.translate (h.deep hp) (by omega) hr hi (ha.deep hp) hs

end Patterns.Weighted.AxisFlow
