import Patterns.AxisFlowCentralMass

/-!
# One ordinary step decreases the higher-order mean

Multiply each term by its actual order mass.
The lower bound on distance and the lower bound
on movement then apply to exactly the same sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

def stepCredit (T : ℝ) := 43/150*T

theorem Inside.walk_credit (h : Inside p n (i+4) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i ≤ s+2)
    (ht : Reaches m p n i s a T) :
    firstMoment (walk m p n i a) (s+1) ≤
      (atOrder m p n s i a-stepCredit T)*walk m p n i a (s+1) := by
  have he (j : ℕ) (hj : j ∈ range p) :
      firstMoment (tier m p n i (a+j+1)) (s+1) ≤
        atOrder m p n s i a*tier m p n i (a+j+1) (s+1)-
          43/100*(((j:ℝ)+1)*tier m p n i (a+j+1) (s+1)) := by
    have := mem_range.mp hj
    have hf := h.shift (by omega : a+j+1 ≤ a+p)
    have hg := ((hf.fewer (by omega : i ≤ i+2)).mass_pos m hp (by omega) (by omega)).2
    have hw := (hf.full_move (by omega : a ≤ a+j+1) m hp (by omega) (by omega)).1
    rw [Nat.cast_succ,Nat.cast_add] at hw
    rw [← mean_mul hg]
    unfold atOrder at hw ⊢
    linarith only [mul_le_mul_of_nonneg_right hw hg.le]
  have hh := sum_le_sum he
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hh
  have hx := h.distance_bound m hp hs hi ht
  unfold firstMoment at hh ⊢
  rw [← mul_sum] at hh
  unfold walk at hx ⊢
  unfold stepCredit
  linarith only [hh,hx]

def rowCap (m : Model Z) (p n i s : ℕ) :=
  timeCap p s (freeMean (tier m p n i 0) s)

theorem Inside.reach (h : Inside p n (i+6) 0 s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i ≤ s+2) (ha : a ≤ p) :
    Reaches m p n i s a (rowCap m p n i s) := by
  have ht := ((h.fewer (by omega : i+2 ≤ i+6)).full m hp (by omega) (by omega)).time
  have hb := h.pair.shift (by omega : a+p ≤ 0+p+p)
  have hw := (hb.order_move (Nat.zero_le _) m hp hs hi).2
  have he : (a:ℝ) ≤ p := Nat.cast_le.mpr ha
  rw [Nat.cast_add,Nat.cast_zero] at hw
  exact ⟨ht.1,ht.2.1,by unfold rowCap; linarith only [hw,he,ht.2.2]⟩

theorem Inside.next_reach (h : Inside p n (i+6) 0 s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i ≤ s+2) :
    Reaches m p n (i+1) s 0 (rowCap m p n i s) := by
  have ht := h.reach m hp hs hi (le_rfl : p ≤ p)
  obtain ⟨s,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have hh := (h.pair.lower (Nat.le_succ s)).below m hp (by omega) hi
  rw [zero_add] at hh
  exact ⟨ht.1,ht.2.1,by rw [zero_add]; exact ht.2.2.trans (add_le_add hh le_rfl)⟩

end Patterns.Weighted.AxisFlow
