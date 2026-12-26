import Patterns.FiniteAxisEight
import Patterns.FiniteAxisQuintic

/-!
# Exact onset at length eight

This is a statement about the shortest failing word. It does not
identify the endpoint for the infimum over all word lengths.
-/

namespace Patterns.Weighted.FiniteAxis
open Axis Joint IntPoly Low

def eight : Center := ⟨true,true,1,0,8,3,by decide,by decide,by decide⟩

variable {P K : ℕ} {z t : ℝ}

theorem eight_odd (z : ℝ) :
    value z (odd 1 3 (encode eight)) = 100 * quintic z := by
  have hh : odd 1 3 (encode eight) = [-400,-5200,-25900,-50200,-27600,2400] :=
    by decide +kernel
  rw [hh]
  norm_num [value,quintic]
  ring

theorem eight_supported (hz : 0 ≤ z) : 0 < eight.row z eight.k := by
  have hh : counts true true 1 8 3 = [5,30] := by decide +kernel
  rw [← value_counts eight hz]
  change 0 < value z (counts true true 1 8 3)
  rw [hh]
  norm_num [value]
  positivity

theorem eight_fails (hk : K = 2 ∨ K = 3) (hz : 0 ≤ z) (hq : 0 < quintic z) :
    fails 1 K eight z := by
  have hi := eight_supported hz
  have he := (odd_iff (by decide : 1 ≤ 1) hz hi 3).mp
    (show 0 < value z (odd 1 3 (encode eight)) by rw [eight_odd]; positivity)
  have hj : firstOddAtLeast K = 3 := by rcases hk with rfl|rfl <;> decide
  obtain ⟨t,⟨ht,hr⟩,_⟩ := quintic_root
  have hl : 13 < z :=
    lt_trans (by linarith only [(quintic_enclosure ht hr).1] : (13:ℝ) < t)
      ((quintic_pos_iff ht hr hz).mp hq)
  have h₀ : oddGap 3 13 < scale 1 K := by
    rcases hk with rfl|rfl <;> norm_num [oddGap,Switch.loss,Switch.pol,scale]
  have hs : oddGap 3 z < scale 1 K :=
    (oddGap_strict (by decide) (by norm_num) hl).trans h₀
  simp only [Nat.cast_one,one_pow,div_one] at he
  refine ⟨⟨le_rfl,show K ≤ 3 by omega⟩,hi,?_⟩
  simpa only [reference,hj,Nat.cast_one,one_pow,div_one,min_eq_right hs.le] using he

theorem eight_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    boundedFailure P K 8 z ↔ P = 1 ∧ (K = 2 ∨ K = 3) ∧ 0 < quintic z := by
  constructor
  · rintro ⟨c,hn,hf⟩
    obtain ⟨hn',hp',hk',hb,hu,rfl,hs⟩ := first_possible hp hk hz hn hf
    have hh := (odd_iff (by decide : 1 ≤ 1) hz hf.2.1 (firstOddAtLeast K)).mpr
      (hf.2.2.trans_le (min_le_right _ _))
    have hj : firstOddAtLeast K = 3 := by rcases hs with rfl|rfl <;> decide
    have he : encode c = encode eight := by
      rw [encode,hb,hu,hp',hn',hk']
      rfl
    rw [he,hj,eight_odd] at hh
    exact ⟨rfl,hs,by linarith only [hh]⟩
  rintro ⟨rfl,hs,hq⟩
  exact ⟨eight,le_rfl,eight_fails hs hz hq⟩

theorem shortest_eight (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (ht : 0 < t) (he : quintic t = 0) :
    IsLeast {N : ℕ | boundedFailure P K N z} 8 ↔ P = 1 ∧ (K = 2 ∨ K = 3) ∧ t < z := by
  rw [← quintic_pos_iff ht he hz,← eight_iff hp hk hz]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro N hn
  by_contra! hl
  exact seven hp hk hz (extend_failure (show N ≤ 7 by omega) hn)

end Patterns.Weighted.FiniteAxis
