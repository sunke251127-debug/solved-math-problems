import Patterns.AxisFlowCentralBranches

/-!
# A decrease of two single-step credits

The initial double step can pay three credits.
An ordinary step followed by a double step needs
one of them, and has no greater total mass.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem Inside.walk_part (h : Inside p n (i+2) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i ≤ s+2) :
    walk m p n i a (s+1) ≤ tier m p n (i+1) a (s+1) := by
  cases i with
  | zero =>
    rw [expand_one]
    have ht := ((h.fewer (by omega : 0 ≤ 0+2)).mass_pos m hp (by omega) (by omega)).2
    exact le_add_of_nonneg_right (mul_nonneg m.hb ht.le)
  | succ i =>
    rw [expand_two]
    have ht := ((h.pair.fewer (Nat.le_succ i)).mass_pos m hp (by omega) (by omega)).2
    exact le_add_of_nonneg_right (mul_nonneg m.hz ht.le)

theorem Inside.full_credit (h : Inside p n (i+6) 0 s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i ≤ s+2)
    (ht : T = rowCap m p n i s) :
    3*stepCredit T ≤ atOrder m p n s i 0-atOrder m p n s i p := by
  have hh := ((h.fewer (by omega : i+4 ≤ i+6)).shift (le_of_eq (Nat.zero_add p).symm)).full_move
    (Nat.zero_le _) m hp (by omega) (by omega)
  have he := ((h.fewer (by omega : i+2 ≤ i+6)).full m hp (by omega) (by omega)).time.2.1
  rw [ht,rowCap,stepCredit]
  rw [Nat.cast_zero] at hh
  linarith only [hh.1,he,Nat.cast_nonneg (α:=ℝ) p]

theorem Inside.two_credits (h : Inside p n (i+1+6) 0 s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i+2 ≤ s+2)
    (ht : T = rowCap m p n (i+1) s) :
    2*stepCredit T ≤ atOrder m p n s (i+1) 0-atOrder m p n s (i+3) 0 := by
  have hb := h.shift (le_of_eq (Nat.zero_add p).symm)
  have ht' := h.reach m hp hs (by omega) (Nat.zero_le p)
  have hn : 0 ≤ stepCredit T := by
    rw [ht,stepCredit]
    exact mul_nonneg (by norm_num) (le_trans (by positivity) ht'.1)
  have hg := ((h.fewer (by omega : i+3 ≤ i+1+6)).mass_pos m hp (by omega) (by omega)).2
  have hf := ((hb.fewer (by omega : i+1 ≤ i+1+4)).mass_pos m hp (by omega) (by omega)).2
  have he := h.first_two m hp hs hi ht
  have hh := mul_le_mul_of_nonneg_right (h.full_credit m hp hs (by omega) ht) hf.le
  have hw := mul_le_mul_of_nonneg_left
    ((hb.fewer (by omega : i+2 ≤ i+1+4)).walk_part m hp hs (by omega)) hn
  unfold atOrder at he hh ⊢
  rw [sub_mul,mean_mul hf] at hh
  apply le_of_mul_le_mul_right _ hg
  rw [sub_mul,mean_mul hg,ordinary_mix,expand_two m p n (i+1) 0 (s+1),zero_add]
  linarith only [he,mul_le_mul_of_nonneg_left hh m.hz,mul_le_mul_of_nonneg_left hw m.hz]

end Patterns.Weighted.AxisFlow
