import Patterns.LastShiftNumber
import Patterns.LongPatternMinimum

/-!
# Counting all attaining centers, including every split

A column is recorded by a center at length one. The length is
a label only. This gives a finite domain without assuming an
upper bound on the lengths that actually win.
-/

noncomputable section
namespace Patterns.Weighted.LastShift
open Axis Joint LongPattern Set

def columns (P K J B : ℕ) := {c : Center | c.fits P K ∧ c.k ≤ J ∧ c.p < B ∧ c.n = 1}

def attaining (P K J : ℕ) (z y : ℝ) :=
  {c : Center | c.fits P K ∧ c.k ≤ J ∧ 0 < c.row z c.k ∧ c.gap z = y}

def columnBudget (J B : ℕ) := (J+2)*B + 2*(J+1)
def budget (J B : ℕ) := 4*B^2*J*columnBudget J B

variable {P K J B : ℕ} {c : Center} {z y U : ℝ}

theorem column_count (P K J B : ℕ) :
    (columns P K J B).Finite ∧ (columns P K J B).ncard ≤ 4*B^2*J := by
  let keys := (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
    (Finset.range B ×ˢ (Finset.range B ×ˢ Finset.Icc 1 J)))
  let f (d : Center) := (d.base,d.start,d.a,d.b,d.k)
  have hf : MapsTo f (columns P K J B) (↑keys) := by
    rintro d ⟨_,hk,hb,_⟩
    unfold Center.p at hb
    simp only [keys,f,Finset.mem_coe,Finset.mem_product,Finset.mem_univ,Finset.mem_Icc,
      Finset.mem_range,true_and]
    exact ⟨by omega,by omega,d.hk,hk⟩
  have hi : InjOn f (columns P K J B) := by
    intro d hd e he h
    have hn := hd.2.2.2.trans he.2.2.2.symm
    cases d
    cases e
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    cases hn
    rfl
  have ht := keys.finite_toSet
  refine ⟨Finite.of_injOn hf hi ht,(ncard_le_ncard_of_injOn f (fun _ h => hf h) hi ht).trans ?_⟩
  rw [ncard_coe_finset]
  apply le_of_eq
  simp [keys]
  ring

theorem budget_le (hi : c.k ≤ J) (hb : c.p < B) :
    cutoff c - 1 + 2*(c.k+degreeShift c) ≤ columnBudget J B := by
  have hd : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hu : offset c ≤ 1 := by unfold offset; split <;> omega
  have hh := Nat.mul_le_mul (show c.k+1+rowShift c ≤ J+2 by omega) hb.le
  unfold columnBudget cutoff
  omega

theorem column_lower (hi : c.k ≤ J) (hc : c.fits P K)
    (hy : y ∈ lowerBounds (scores P K J z)) : Lower c z y :=
  fun n hn hs => hy ⟨resize c n hn,hc,hi,hs,rfl⟩

theorem bound_columns (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (hu : z ≤ U)
    (he : y ≤ reference P K z) (hc : c ∈ attaining P K J z y) :
    resize c 1 le_rfl ∈ columns P K J (bound J U) :=
  ⟨hc.1,hc.2.1,below (c:=c) hp hk hz hu hc.1 hc.2.1 hc.2.2.1 (hc.2.2.2.le.trans he),rfl⟩

def fiber (c : Center) (z y : ℝ) :=
  {d : Center | resize d 1 le_rfl = c ∧ 0 < d.row z d.k ∧ d.gap z = y}

theorem fiber_count (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (he : y ≤ reference P K z) (hy : y ∈ lowerBounds (scores P K J z))
    (hc : c ∈ columns P K J B) :
    (fiber c z y).Finite ∧ (fiber c z y).ncard ≤ columnBudget J B := by
  obtain ⟨hf,hb⟩ := count_all hp hk hc.1 hz he (column_lower hc.2.1 hc.1 hy)
  have hm : MapsTo Center.n (fiber c z y) (lengths c z y) := by
    rintro d ⟨hd,hi,hg⟩
    rw [← hd]
    exact ⟨d.hn,hi,hg⟩
  have hi : InjOn Center.n (fiber c z y) := by
    intro d hd e he' hn
    have h := hd.1.trans he'.1.symm
    cases d
    cases e
    simp only [resize,Center.mk.injEq] at h
    grind
  exact ⟨Finite.of_injOn hm hi hf,(ncard_le_ncard_of_injOn Center.n (fun _ h => hm h) hi hf).trans
    (hb.trans (budget_le hc.2.1 hc.2.2.1))⟩

end Patterns.Weighted.LastShift
