import Patterns.DimerSignEndpoint
import Patterns.DimerSignLevels

/-!
# Moving the two binomial degrees toward one another

Any unimodal multiplicities whose intervals have the required
midpoint property give the comparison. The shift cancellation
and the endpoint comparison are independent of the tiling model.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {c : ℤ} {S : Finset ℤ} {U : ℤ → ℕ}

def dropAt (s : ℕ) (p c i : ℤ) :=
  H s (p+i) (p+c-i) - H s (p+(i+1)) (p+c-(i+1))

theorem layer_nonneg (s : ℕ) (p : ℤ) (hc : Covers S U) (hp : Peaks U)
    (hr : RightOf U c) (b : ℕ) :
    0 ≤ ∑ i ∈ level S U b, dropAt s p c i := by
  rcases (level S U b).eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨u,v,hu,hv,hs⟩ := interval_of_peaks hc hp hr he
  rw [hs]
  change 0 ≤ ∑ i ∈ Icc u v, ((fun j => H s (p+j) (p+c-j)) i -
    (fun j => H s (p+j) (p+c-j)) (i+1))
  rw [interval_sum _ hu]
  apply sub_nonneg.mpr
  exact endpoint _ (by omega) (by omega) (by omega)

theorem weighted_drop (s : ℕ) (p : ℤ) (hc : Covers S U) (hp : Peaks U)
    (hr : RightOf U c) :
    0 ≤ ∑ i ∈ S, (U i:ℝ) * dropAt s p c i := by
  rw [layers S U _ (∑ i ∈ S, U i) (fun i hi =>
    single_le_sum (f:=U) (fun _ _ => Nat.zero_le _) hi)]
  exact sum_nonneg fun _ _ => layer_nonneg s p hc hp hr _

theorem degree_move (s : ℕ) (p : ℤ) (hc : Covers S U) (hp : Peaks U)
    (hr : RightOf U c) :
    (∑ i ∈ S, (U i:ℝ) * (D s (p+i+1) * D (s+2) (p+c-i-1))) ≤
      ∑ i ∈ S, (U i:ℝ) * (D (s+1) (p+i) * D (s+1) (p+c-i)) := by
  rw [← sub_nonneg,← sum_sub_distrib]
  apply le_of_le_of_eq (weighted_drop (s+1) p hc hp hr)
  refine sum_congr rfl ?_
  intro i _
  rw [← mul_sub,telescope,dropAt,show p+(i+1)=p+i+1 by omega,
    show p+c-(i+1)=p+c-i-1 by omega]

end Patterns.Weighted.DimerSign
