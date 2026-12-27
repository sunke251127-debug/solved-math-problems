import Patterns.AxisFlowCentralWalk

/-!
# Payment for the ordinary-then-double branch

Expand the first two slots. At each ordinary
offset the loss of one credit is charged only
to branches taking a double step next.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem Inside.branch_credit (h : Inside p n (i+1+6) 0 s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i+1 ≤ s+2)
    (ha : a ≤ p) (ht : T = rowCap m p n (i+1) s) :
    firstMoment (tier m p n (i+2) a) (s+1) +
      43/100*((a:ℝ)*tier m p n (i+2) a (s+1)) ≤
    (atOrder m p n s (i+1) 0-stepCredit T)*tier m p n (i+2) a (s+1) +
      stepCredit T*(m.z*tier m p n i (a+p) (s+1)) := by
  have hb := h.shift (by omega : a ≤ 0+p)
  have hh := hb.walk_credit m hp hs hi (h.reach m hp hs hi ha)
  have hu := (hb.fewer (by omega : i+4 ≤ i+1+4)).below m hp (by omega) (by omega)
  have hf := ((hb.pair.fewer (by omega : i ≤ i+1+2)).mass_pos m hp (by omega) (by omega)).2
  have hg := ((hb.fewer (by omega : i+2 ≤ i+1+4)).mass_pos m hp (by omega) (by omega)).2
  have he := mul_le_mul_of_nonneg_right hu hf.le
  have hd := ((hb.fewer (by omega : i+1+2 ≤ i+1+4)).full_move
    (Nat.zero_le _) m hp (by omega) (by omega)).1
  rw [Nat.cast_zero,sub_zero] at hd
  have hx := mul_le_mul_of_nonneg_right hd hg.le
  rw [expand_two m p n i a (s+1)] at hx
  unfold atOrder at he
  rw [mean_mul hf] at he
  rw [ht,ordinary_mix,expand_two m p n i a (s+1)]
  unfold atOrder at hx hh ⊢
  linarith only [hx,hh,mul_le_mul_of_nonneg_left he m.hz]

theorem Inside.first_two (h : Inside p n (i+1+6) 0 s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i+2 ≤ s+2)
    (ht : T = rowCap m p n (i+1) s) :
    firstMoment (walk m p n (i+2) 0) (s+1) ≤
    (atOrder m p n s (i+1) 0-2*stepCredit T)*walk m p n (i+2) 0 (s+1) +
      stepCredit T*(m.z*walk m p n i p (s+1)) := by
  have he (j : ℕ) (hj : j ∈ range p) :
      firstMoment (tier m p n (i+2) (0+j+1)) (s+1) +
        43/100*(((j:ℝ)+1)*tier m p n (i+2) (0+j+1) (s+1)) ≤
      (atOrder m p n s (i+1) 0-stepCredit T)*tier m p n (i+2) (0+j+1) (s+1) +
        stepCredit T*(m.z*tier m p n i (p+j+1) (s+1)) := by
    have := mem_range.mp hj
    have hh := h.branch_credit m hp hs (by omega) (by omega : 0+j+1 ≤ p) ht
    rw [show 0+j+1+p=p+j+1 by omega,Nat.cast_succ,Nat.cast_add,Nat.cast_zero,zero_add] at hh
    simpa only [zero_add] using hh
  have hu := sum_le_sum he
  have hw := (h.fewer (by omega : i+2+4 ≤ i+1+6)).distance_bound m hp hs hi
    (h.next_reach m hp hs (by omega))
  simp only [firstMoment,sum_add_distrib,← mul_sum] at hu
  unfold firstMoment walk
  unfold walk at hw
  rw [ht] at hu ⊢
  unfold stepCredit at hu ⊢
  linarith only [hu,hw]

end Patterns.Weighted.AxisFlow
