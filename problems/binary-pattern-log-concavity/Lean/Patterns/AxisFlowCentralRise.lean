import Patterns.AxisFlowCentralBounds

/-!
# A lower bound on each step including a marked initial edge

At order one higher, the relative variance estimate
is exactly the defect of a single length increment.
The lower bound is forty-three hundredths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem Inside.full_step (h : Inside p n (i+2) (a+1) s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 276 ≤ s) (hi : i ≤ s+3) :
    43/100 ≤ atOrder m p n s i a-atOrder m p n s i (a+1) ∧
    atOrder m p n s i a-atOrder m p n s i (a+1) ≤ 1 := by
  have hp' : 0 < p := by omega
  have hf := h.fewer (by omega : i ≤ i+2)
  have ht := h.full m hp hs hi
  obtain ⟨hu,hv⟩ := hf.mass_pos m hp (by omega) (by omega)
  have hw := ((hf.earlier (Nat.le_succ a)).mass_pos m hp (by omega) (by omega)).2
  have he := pascal_defect hw hu hv (tier_pascal m p n i a s h.le)
    (tier_pascal m p n i a (s+1) h.le)
  have hh := lt_of_lt_of_le (by positivity) ht.floor
  have hc := mul_pos hh (add_pos hh (by positivity : (0:ℝ) < s+1))
  unfold atOrder
  constructor
  · apply le_of_mul_le_mul_right _ hc
    linarith only [he,ht.scale]
  apply le_of_mul_le_mul_right _ hc
  linarith only [he,mul_nonneg (by positivity : 0 ≤ (s:ℝ)+1) ht.nn]

theorem Inside.full_move (h : Inside p n (i+2) b s) (hab : a ≤ b)
    (m : Model Z) (hp : 55 ≤ p) (hs : 276 ≤ s) (hi : i ≤ s+3) :
    43/100*((b:ℝ)-a) ≤ atOrder m p n s i a-atOrder m p n s i b ∧
    atOrder m p n s i a-atOrder m p n s i b ≤ (b:ℝ)-a := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    obtain ⟨hl,hu⟩ := h.full_step m hp hs hi
    obtain ⟨hl',hu'⟩ := ih (h.earlier (Nat.le_succ _))
    rw [Nat.cast_succ]
    constructor <;> linarith only [hl,hu,hl',hu']

theorem Inside.before (h : Inside p n (i+2) b s) (hab : a ≤ b)
    (m : Model Z) (hp : 55 ≤ p) (hs : 276 ≤ s) (hi : i ≤ s+3) :
    atOrder m p n s i b ≤ atOrder m p n s i a := by
  have ht : (a:ℝ) ≤ b := Nat.cast_le.mpr hab
  linarith only [ht,(h.full_move hab m hp hs hi).1]

end Patterns.Weighted.AxisFlow
