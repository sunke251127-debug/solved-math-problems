import Patterns.DimerSignBound
import Patterns.DimerSignProfile

/-!
# Explicit score bounds, with a gap away from the best excess

No compactness argument is needed for these upper bounds.
Every positive loss determines a singular index. The second
largest profile value suffices away from the maximizing indices.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Axis

variable {c : Center} {e : Bool} {z : ℝ}

theorem by_profile (hp : c.p=1) (hz : 0 < z) (he : Excess.edge c=e) :
    Excess.loss c z < 0 ∨
      ∃ d, Excess.excess c=HermiteRate.index e d ∧
        Excess.loss c z < HermiteRate.bound e d + 4/((c.k:ℝ)+1) := by
  rcases lt_or_ge (Excess.excess c) 3 with hm|hm
  · exact .inl (Excess.small hp hz hm)
  by_cases ho : Excess.R c c.k%2=0
  · have h := even_gap hp hz (show Excess.R c c.k=2*(Excess.R c c.k/2) by omega)
    exact .inl (div_neg_of_neg_of_pos (neg_neg_of_pos h) hz)
  let b := Excess.R c c.k/2
  have hr : Excess.R c c.k=2*b+1 := by unfold b; omega
  have hh : (frame c hm).e=if e then 1 else 0 := by
    rw [← he,Excess.bit]
    rfl
  obtain ⟨d,hd,hb⟩ := Frame.profile_index (p:=frame c hm) (b:=b) hr hh
  exact .inr ⟨d,hd,(odd_rate hp hz hm hr).trans_le hb⟩

theorem peak_bound (hp : c.p=1) (hz : 0 < z) (he : Excess.edge c=e) :
    Excess.loss c z < HermiteRate.peak e + 4/((c.k:ℝ)+1) := by
  rcases by_profile hp hz he with h|⟨d,_,h⟩
  · exact h.trans (add_pos (HermiteRate.peak_pos e) (by positivity))
  exact h.trans_le (add_le_add (HermiteRate.best e d) le_rfl)

theorem second_bound (hp : c.p=1) (hz : 0 < z) (he : Excess.edge c=e)
    (hs : ¬HermiteRate.special e (Excess.excess c)) :
    Excess.loss c z < HermiteRate.runnerUp e + 4/((c.k:ℝ)+1) := by
  rcases by_profile hp hz he with h|⟨d,hd,h⟩
  · exact h.trans (add_pos (HermiteRate.gap e).1 (by positivity))
  have hw : ¬HermiteRate.top e d := fun ht => hs (HermiteRate.special_iff.mpr ⟨d,ht,hd⟩)
  exact h.trans_le (add_le_add (HermiteRate.other hw) le_rfl)

theorem threshold (hp : c.p=1) (hz : 0 < z) (he : Excess.edge c=e) {u : ℝ}
    (h : 4 ≤ ((c.k:ℝ)+1)*(u-HermiteRate.peak e)) :
    Excess.loss c z < u := by
  apply (peak_bound hp hz he).trans_le
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity),mul_comm]
  exact h

end Patterns.Weighted.DimerSign
