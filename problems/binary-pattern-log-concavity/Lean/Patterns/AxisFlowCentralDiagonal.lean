import Patterns.AxisFlowCentralAdvance
import Patterns.AxisFlowCentral

/-!
# The diagonal gain in the middle band

The increase of the order costs at most 57/100 of
the common allowance. The two credits are worth
43/75, leaving a strictly positive difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem Inside.improvement (h : Inside p n (i+1+6) 0 s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i+2 ≤ s+2) :
    freeMean (tier m p n (i+3) 0) (s+1) < freeMean (tier m p n (i+1) 0) s := by
  have ht := (h.fewer (by omega : i+1+2 ≤ i+1+6)).full m hp (by omega) (by omega)
  have hh := h.two_credits m hp hs hi rfl
  have he := cap_charge ht hp
  have hp' : (55:ℝ) ≤ p := by exact_mod_cast hp
  unfold stepCredit rowCap atOrder at hh
  linarith only [hh,he,ht.time.1,hp']

theorem Inside.diagonal (h : Inside p n (i+1+6) 0 s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 277 ≤ s) (hi : i+2 ≤ s+2) :
    ((s:ℝ)+2)*tier m p n (i+1) 0 s*tier m p n (i+3) 0 (s+2) <
    ((s:ℝ)+1)*tier m p n (i+1) 0 (s+1)*tier m p n (i+3) 0 (s+1) := by
  have hf := ((h.fewer (by omega : i+1 ≤ i+1+6)).mass_pos m hp (by omega) (by omega)).1
  have hg := ((h.fewer (by omega : i+3 ≤ i+1+6)).mass_pos m hp (by omega) (by omega)).2
  have ht := h.improvement m hp hs hi
  rw [freeMean,freeMean,div_lt_div_iff₀ hg hf,firstMoment,firstMoment,Nat.cast_succ] at ht
  linarith only [ht]

theorem Central.diagonal (h : Central p n r s) (m : Model Z) :
    ((s:ℝ)+1)*tier m p n (r-1) 0 (s-1)*tier m p n (r+1) 0 (s+1) <
    s*tier m p n (r-1) 0 s*tier m p n (r+1) 0 s := by
  have hs := h.order
  have hr := h.left
  have hi := h.right
  obtain ⟨s,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  obtain ⟨r,rfl⟩ : ∃ j, r=j+2 := ⟨r-2,by omega⟩
  have ht := ((h.reserve.fewer (by omega : r+1+6 ≤ r+2+7)).lower
    (Nat.le_succ s)).diagonal m h.width (by omega) (by omega)
  rw [Nat.cast_succ,show (s:ℝ)+1+1=s+2 by ring]
  exact ht

end Patterns.Weighted.AxisFlow
