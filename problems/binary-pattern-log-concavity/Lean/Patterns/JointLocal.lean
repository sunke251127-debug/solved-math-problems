import Patterns.JointActive
import Patterns.JointRate
import Patterns.JointFailure
import Patterns.AxisFamilies

/-!
# A uniform strict tail below the first-order obstruction

Every finite set of eligible columns is safe for all sufficiently
long words, throughout a neighborhood, wherever the first correction
at the first retained odd score is positive and the weight is at least
one. No hypothesis about validity or global reduction is required.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Eventual Filter Topology Set

variable {P K : ℕ} {t : ℝ} {s : Set Center}

theorem active_rate (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t)
    (c : Center) (hc : c.fits P K) (he : reference P K t = (quotient c).val t 0) :
    (quotient c).step.val t 0 =
      ((c.k:ℝ)+1-reference P K t)*firstCoeff P (firstOddAtLeast K) t := by
  have ht' := zero_lt_one.trans_le ht
  let w := c.atWeight t ht'.le
  have hl : column w.model (w.correction false) c.k = reference P K t :=
    (quotient_limit c ht'.le).symm.trans he.symm
  obtain ⟨hb,hs,ha,hj⟩ := active w hp hk hc.1 hc.2 ht hl
  have ho : c.k%2 = 1 := hj ▸ firstOddAtLeast_odd K
  have hd : bend w c.k = firstCoeff P (firstOddAtLeast K) t :=
    (bend_eq w hb hs ha rfl ho).trans (by rw [hj]; rfl)
  have hv := first_value c ht'
  dsimp only at hv
  rw [show column (c.atWeight t ht'.le).model _ _ = _ from hl,
    show bend (c.atWeight t ht'.le) c.k = _ from hd] at hv
  exact hv

theorem strict_long (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t)
    (hd : 0 < firstCoeff P (firstOddAtLeast K) t) (c : Center) (hc : c.fits P K) :
    ∀ᶠ x in around t, 0 < counts c x.1 x.2 c.k ∧
      reference P K x.1 < trial c x.1 x.2 := by
  have ht' := zero_lt_one.trans_le ht
  rcases (reference_le hp hk ht'.le c hc).eq_or_lt with he|he
  · have h : 0 < (quotient c).step.val t 0 := by
      rw [active_rate hp hk ht c hc he]
      exact mul_pos (sub_pos.mpr (reference_lt P K c.k t)) hd
    filter_upwards [supported c ht',tendsto_fst.eventually (lt_mem_nhds ht'),
      (first_joint c ht').eventually_const_lt h] with x hx hz h'
    exact ⟨hx.1,(reference_le hp hk (le_of_lt hz) c hc).trans_lt
      (sub_pos.mp (pos_of_mul_pos_right h' (Nat.cast_nonneg _)))⟩
  have h₁ := (quotient c).joint (quotient_origin c ht'.le)
  have h₂ : Tendsto (fun x : ℝ × ℕ => reference P K x.1) (around t)
      (𝓝 (reference P K t)) := (reference_continuousAt P K ht'.le).tendsto.comp tendsto_fst
  filter_upwards [supported c ht',h₂.eventually_lt h₁ he] with x hx hh
  exact ⟨hx.1,hh.trans_eq hx.2⟩

theorem uniform_strict (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t)
    (hd : 0 < firstCoeff P (firstOddAtLeast K) t)
    (hs : s.Finite) (hf : ∀ c ∈ s, c.fits P K) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝 t, ∀ n ≥ N, ∀ c ∈ s,
      0 < counts c z n c.k ∧ reference P K z < trial c z n := by
  apply rectangle
  exact (eventually_all_finite hs).mpr fun c hc => strict_long hp hk ht hd c (hf c hc)

end Patterns.Weighted.Joint
