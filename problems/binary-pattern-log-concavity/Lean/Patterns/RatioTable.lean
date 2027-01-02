import Patterns.RatioBand
import Patterns.ContactFinite

/-!
# An explicit finite set for all sufficiently large weights

A direct length bound now applies even to nonminimal failures.
Neither the pattern nor the word-length bound needs an unknown
constant from compactness.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Axis Joint Filter Set

variable {P K J : ℕ} {c : Center}

def limit (P K J : ℕ) := (J+1)/2*(Uniform.bound P K J-1)+J+3

def candidates (P K J : ℕ) : Set Center :=
  {c | c.fits P K ∧ c.k ≤ J ∧ 3 ≤ c.p ∧ c.p < Uniform.bound P K J ∧ c.n < needed c}

theorem limit_le (hi : c.k ≤ J) (hu : c.p < Uniform.bound P K J) :
    needed c ≤ limit P K J := by
  have ha : offset c ≤ 1 := by unfold offset; split <;> omega
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hs : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  have h : (c.k+rowShift c)/2*c.p ≤ (J+1)/2*(Uniform.bound P K J-1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold needed limit
  split <;> omega

theorem finite (P K J : ℕ) : (candidates P K J).Finite := by
  let B := Uniform.bound P K J
  let code (c : Center) := (c.base,c.start,c.a,c.b,c.n,c.k)
  have hf := (finite_univ (α:=Bool)).prod ((finite_univ (α:=Bool)).prod
    ((finite_Iio B).prod ((finite_Iio B).prod
      ((finite_Iio (limit P K J)).prod (finite_Iic J)))))
  apply Set.Finite.of_injOn (f:=code) _ _ hf
  · rintro c ⟨_,hi,_,hu,hn⟩
    have hl := hn.trans_le (limit_le hi hu)
    unfold Center.p at hu
    exact ⟨mem_univ _,mem_univ _,by change c.a < Uniform.bound P K J; omega,
      by change c.b < Uniform.bound P K J; omega,hl,hi⟩
  · rintro c _ d _ he
    cases c
    cases d
    simp only [code,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
    rfl

theorem table (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
      c.gap z ≤ reference P K z → c ∈ candidates P K J := by
  filter_upwards [band_strict hp hk hj J,eventually_ge_atTop (0:ℝ)] with z h hz c hc hi hb hg
  have hn : c.n < needed c := lt_of_not_ge fun ht => hg.not_gt (h c hc hi hb ht)
  have ha : 2 < c.p := lt_of_not_ge fun hl => hn.not_ge (small hl hz hg)
  exact ⟨hc,hi,ha,
    Uniform.below hp hk hz hc hi hb hg,hn⟩

theorem no_contacts (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.k ≤ J → ¬contact P K c z := by
  obtain ⟨v,hv⟩ := (bounded_finite hp hk (limit P K J)).bddAbove
  filter_upwards [table hp hk hj J,eventually_ge_atTop (0:ℝ),eventually_gt_atTop v]
    with z hh hz hl c hi hc
  obtain ⟨_,_,_,hu,hn⟩ := hh c hc.1 hi hc.2.1 hc.2.2.le
  exact hl.not_ge (hv (show z ∈ {z : ℝ | 0 ≤ z ∧ boundedContact P K (limit P K J) z} from
    ⟨hz,c,hn.le.trans (limit_le hi hu),hc⟩))

end Patterns.Weighted.Ratio
