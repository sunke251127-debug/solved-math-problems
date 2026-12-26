import Patterns.LastShiftWitness
import Patterns.LastShiftDegree

/-!
# A uniform count of the lengths attaining a lower bound

The lower bound may be a strict improvement on the reference.
It is enough to know the bound along the one column being counted.
-/

noncomputable section
namespace Patterns.Weighted.LastShift
open Axis Joint LongPattern LocalAxis Polynomial Set Filter Topology

def Lower (c : Center) (z y : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < counts c z n c.k → y ≤ trial c z n

def lengths (c : Center) (z y : ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ 0 < counts c z n c.k ∧ trial c z n = y}

def cutoff (c : Center) := offset c + (c.k+1+rowShift c)*c.p

variable {c : Center} {P K n : ℕ} {z y : ℝ}

theorem lower_nonconstant (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 < z) (hy : y ≤ reference P K z) (hv : Lower c z y) :
    level c z y ≠ 0 := by
  intro h
  have he : (quotient c).val z 0 = y := by
    have h₀ := congrArg (Polynomial.eval (0:ℝ)) h
    rw [level_eval,eval_zero] at h₀
    exact (div_eq_iff (quotient_origin c hz.le)).mpr (sub_eq_zero.mp h₀)
  have hh := hy.antisymm ((reference_le hp hk hz.le c hc).trans_eq he)
  rw [hh] at hv h
  exact no_flat hp hk hc hz.le hv ((identity_iff hz).mp h)

theorem length_root (hz : 0 ≤ z) (he : level c z y ≠ 0) (h : n ∈ lengths c z y)
    (hn : cutoff c ≤ n) : 1/(n:ℝ) ∈ (level c z y).rootSet ℝ := by
  apply (mem_rootSet_of_ne he).mpr
  change (level c z y).eval (1/(n:ℝ)) = 0
  have ht := literal (c:=c) (y:=y) hz h.1 hn h.2.1
  rw [h.2.2,sub_self,zero_mul] at ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast h.1
  exact (mul_eq_zero.mp ht).resolve_right (by positivity)

theorem count_regular (hz : 0 ≤ z) (he : level c z y ≠ 0) :
    let S := lengths c z y ∩ Ici (cutoff c)
    S.Finite ∧ S.ncard ≤ 2*(c.k+degreeShift c) := by
  let S := lengths c z y ∩ Ici (cutoff c)
  let f (n : ℕ) : ℝ := 1/(n:ℝ)
  have hf : MapsTo f S ((level c z y).rootSet ℝ) :=
    fun _ h => length_root hz he h.1 h.2
  have hi : InjOn f S := by
    intro m _ n _ h
    simpa only [f,one_div,inv_inj,Nat.cast_inj] using h
  have ht := rootSet_finite (level c z y) ℝ
  refine ⟨Finite.of_injOn hf hi ht,?_⟩
  exact (ncard_le_ncard_of_injOn f (fun _ h => hf h) hi ht).trans
    ((ncard_rootSet_le _ _).trans (level_degree c z y))

theorem count_tail (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 ≤ z) (hy : y ≤ reference P K z) (hv : Lower c z y) :
    let S := lengths c z y ∩ Ici (cutoff c)
    S.Finite ∧ S.ncard ≤ 2*(c.k+degreeShift c) := by
  rcases hz.eq_or_lt with he|he
  · have h : lengths c z y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      have hlt := unit_strict hp hk ⟨hz,he ▸ zero_le_one⟩ (resize c n hn.1) hc hn.2.1
      exact hlt.not_ge (hn.2.2.le.trans hy)
    simp [h]
  exact count_regular hz (lower_nonconstant hp hk hc he hy hv)

theorem count_all (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 ≤ z) (hy : y ≤ reference P K z) (hv : Lower c z y) :
    (lengths c z y).Finite ∧
      (lengths c z y).ncard ≤ (cutoff c-1) + 2*(c.k+degreeShift c) := by
  obtain ⟨hf,hb⟩ := count_tail hp hk hc hz hy hv
  have ht : lengths c z y ⊆ Ico 1 (cutoff c) ∪ (lengths c z y ∩ Ici (cutoff c)) :=
    fun n h => (lt_or_ge n _).imp (fun h' => ⟨h.1,h'⟩) (fun h' => ⟨h,h'⟩)
  have ha := (finite_Ico 1 (cutoff c)).union hf
  refine ⟨ha.subset ht,(ncard_le_ncard ht ha).trans ((ncard_union_le _ _).trans ?_)⟩
  rw [← Finset.coe_Ico,ncard_coe_finset,Nat.card_Ico]
  exact Nat.add_le_add_left hb _

end Patterns.Weighted.LastShift
