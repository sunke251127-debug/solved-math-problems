import Patterns.AxisFlowDeepLength
import Patterns.AxisFlowEvenFactor

/-!
# Restoring the score-dependent binomial orders

The common-order test is non-strict. Restoring the
orders makes the conclusion strict, including at a
zero marking weight and at a vanishing boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch

variable {Z : ℝ} {m : Model Z} {p R n r i j a b c s d : ℕ} {e : ℝ}

def Common (m : Model Z) (p n r s : ℕ) (e : ℝ) : Prop :=
  (1-(p:ℝ)/(8*n)) * (row m p s n (r-1) 0 * row m p s n (r+1) 0) ≤
    (1+e)*row m p s n r 0 ^ 2

theorem common_even (m : Model Z) (hp : 49 ≤ p) (hr : 1 ≤ r) (ho : r%2=0)
    (hl : (3*r+4)*p ≤ n) (hs : s ≤ r+1) (hm : m.boundary ≤ 1) :
    Common m p n r s (1/((r:ℝ)*(r+2))) ∧
    ((m.boundary=0 ∨ 3*(p:ℝ) ≤ m.z) → Common m p n r s 0) := by
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+2 := ⟨r/2-1,by omega⟩
  have hp' : 1 ≤ p := by omega
  have ha : Room p (2*j+3) n (2*j+3) 0 := (reserve_long hl).fewer (by omega)
  have h₁ := tier_pos m hp' (ha.fewer (by omega : 2*j+1 ≤ 2*j+3)) (show s ≤ 2*(2*j+3) by omega)
  have h₂ := tier_pos m hp' ha (show s ≤ 2*(2*j+3) by omega)
  have hh := mul_le_of_le_one_left (mul_pos h₁ h₂).le
    (show 1-(p:ℝ)/(8*n) ≤ 1 from sub_le_self _ (by positivity))
  constructor
  · exact hh.trans (even_margin m hp (by omega) (by omega : 2*j+2 ≤ 2*j+3) ha hs hm)
  intro hz
  unfold Common
  apply le_trans hh
  have he := even_order m (by omega : 4 ≤ p) (by omega : 1 ≤ 2*j+3)
    (by omega : 2*j+1 ≤ 2*j+3) ha hs hm hz
  rw [add_zero,one_mul]
  exact sub_nonneg.mp he

theorem common_odd (m : Model Z) (hp : 55 ≤ p) (hr : 279 ≤ r) (ho : r%2=1)
    (hl : (3*r+4)*p ≤ n) (hs : s ≤ r+1) (hu : m.z/(p:ℝ)^2 ≤ 506) :
    Common m p n r s (loss r (m.z/(p:ℝ)^2)) := by
  obtain ⟨i,rfl⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
  exact pay_odd m hp hr ho hl hs hu

theorem deep_restore (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ r) (hs : 1 ≤ s) (hd : s ≤ r+1)
    (hl : (3*r+4)*max p 4 ≤ n) (he : Common m p n r s e) :
    ((s:ℝ)+1)*(row m p (s-1) n (r-1) 0 * row m p (s+1) n (r+1) 0) <
      (s:ℝ)*(1+e)*row m p s n r 0 ^ 2 := by
  obtain ⟨i,rfl⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have ha : DeepRoom p (i+2) n (i+2) 0 := (deep_reserve (p:=p) hl).fewer (by omega)
  have hg := deep_diagonal m hp (by omega : 1 ≤ i+2) (by omega : i+1 ≤ i+2) ha hd
  unfold Common at he
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ (j:ℝ)+1 by positivity)
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at ht ⊢
  linarith only [hg,ht]

theorem restore (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ r) (hs : 1 ≤ s) (hd : s ≤ r+1)
    (hl : (3*r+4)*p ≤ n) (he : Common m p n r s e) :
    ((s:ℝ)+1)*(row m p (s-1) n (r-1) 0 * row m p (s+1) n (r+1) 0) <
      (s:ℝ)*(1+e)*row m p s n r 0 ^ 2 :=
  deep_restore m (by omega) hr hs hd (by rwa [max_eq_left hp]) he

end Patterns.Weighted.AxisFlow
