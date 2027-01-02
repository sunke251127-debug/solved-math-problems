import Patterns.TurningTarget
import Patterns.TurningCuts

/-!
# Transferring the two exact tests to weighted word counts

The assertions hold uniformly for large lengths, including both the
root and weights approaching it from the right. The support at n+1
is checked separately before using the adjacent identity.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Low Filter Topology Set

variable {t z : ℝ} {P K : ℕ} {c : Center}

def limitTest (c : Center) := test (quotient c) (oneCoeff (quotient c))
def adjacentTest (c : Center) := test (quotient c) (twoCoeff (quotient c))

theorem shift (t : ℝ) :
    Tendsto (fun x : ℝ × ℕ => (x.1,x.2+1)) (around t) (around t) :=
  tendsto_fst.prodMk ((tendsto_add_atTop_nat 1).comp tendsto_snd)

structure Identities (c : Center) (z : ℝ) (n : ℕ) : Prop where
  support : 0 < counts c z n c.k
  value : (quotient c).val z (invN n) = trial c z n
  limit : trial c z n - (quotient c).val z 0 = invN n * limitTest c (z,invN n)
  adjacent : trial c z n - trial c z (n+1) =
    (invN n - invN (n+1)) * adjacentTest c (z,invN n)

theorem identities (c : Center) (ht : 0 < t) :
    ∀ᶠ x in around t, Identities c x.1 x.2 := by
  have h : Tendsto (fun x : ℝ × ℕ => (x.1,invN x.2)) (around t) (𝓝 (origin t)) :=
    tendsto_pair t
  have hd := quotient_origin c ht.le
  filter_upwards [supported c ht,(shift t).eventually (supported c ht),
    h.eventually (one_exact _ hd),h.eventually (two_exact _ hd),
    tendsto_snd.eventually (eventually_gt_atTop 0)] with x hs hs' hl ha hn
  refine ⟨hs.1,hs.2,?_,?_⟩
  · rw [← hs.2]
    exact hl
  change (quotient c).val x.1 (invN x.2) - (quotient c).val x.1 (nextInv (invN x.2)) =
    (invN x.2 - nextInv (invN x.2)) * adjacentTest c (x.1,invN x.2) at ha
  rw [invN_next hn] at ha
  exact (congrArg₂ (· - ·) hs.2.symm hs'.2.symm).trans ha

theorem Target.right (h : Target P K c) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hz : t ≤ z) :
    (quotient c).val z 0 = reference P K z := by
  have hp : 1 ≤ P := h.length ▸ c.hp
  have hj : 1 ≤ firstOddAtLeast K := h.score ▸ c.hk
  have hn : firstCoeff P (firstOddAtLeast K) z ≤ 0 := by
    rcases hz.eq_or_lt with rfl|hl
    · exact he.le
    exact ((coeff_sign hp hj ht he (ht.le.trans hz)).2.mpr hl).le
  rw [h.limit (ht.le.trans hz),reference_odd hp (ht.le.trans hz) hn,h.score]

end Patterns.Weighted.Turning
