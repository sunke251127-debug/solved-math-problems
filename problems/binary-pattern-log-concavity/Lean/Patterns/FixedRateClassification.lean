import Patterns.FixedRateFull
import Patterns.FixedRateSpeed

/-!
# Classification of the fixed-center limit for p at least two

If the right entry is absent the limit is zero. If the middle
row falls short of its nominal degree, only two remainders can
give a nonzero limit. No support assumption is needed in Lean
because a zero denominator has quotient zero.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Joint Filter Topology

variable {c : Center}

theorem absent (hp : 2 ≤ c.p) (h : ¬ 0 < c.row 0 (c.k+1)) : HasRate c 0 := by
  have he := (tendsto_const_nhds (x:=-((c.k:ℝ)+1))).div_atTop
    (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop)
  apply he.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  have hn : c.row z (c.k+1) = 0 := by
    apply le_antisymm _ (c.row_nonneg _ hz)
    exact not_lt.mp fun h' =>
      h ((c.support_fixed le_rfl hp _).mpr ((c.support_fixed hz hp _).mp h'))
  simp only [id,Center.gap,hn,mul_zero,zero_div,sub_zero,mul_one]

theorem short_limit (hp : 2 ≤ c.p) (hn : c.n < Ratio.needed c) :
    HasRate c 0 ∨ ∃ m v, Space.Strip c m v := by
  by_cases hi : 0 < c.row 0 (c.k+1)
  · have hh := (c.support_fixed le_rfl hp _).mp hi
    have hp' : 3 ≤ c.p := by
      by_contra! hl
      have he : Ratio.needed c ≤ c.n := by
        unfold Ratio.needed
        rw [show c.p=2 by omega]
        cases hb : c.base <;> cases hs : c.start <;>
          simp [rowShift,degreeShift,offset,boundary,hb,hs] at hh ⊢ <;>
          (first | omega | split <;> omega)
      exact hn.not_ge he
    obtain ⟨l,hl⟩ := Space.top_exists hp le_rfl
      ((c.support_fixed (z:=0) le_rfl hp (c.k-1)).mpr (by omega))
    obtain ⟨m,hm⟩ := Space.top_exists hp le_rfl
      ((c.support_fixed (z:=0) le_rfl hp c.k).mpr (by omega))
    obtain ⟨u,hu⟩ := Space.top_exists hp le_rfl hi
    rcases le_or_gt (l+u) (2*m) with h|h
    · have ht := Space.scaled (e:=2*m+1-(l+u)) hl.bound hm hu.bound (by omega)
      rw [if_neg (by omega)] at ht
      exact .inl ht
    obtain ⟨_,_,v,hv⟩ := Space.restrict hp' hn hl hm hu h
    exact .inr ⟨m,v,hv⟩
  exact .inl (absent hp hi)

theorem short (hp : 2 ≤ c.p) (hn : c.n < Ratio.needed c) :
    ∃ u, HasRate c u ∧ 0 ≤ u ∧ ((c.k:ℝ)+2)*u < 1/2 ∧
      (u=0 ∨ ∃ m v, Space.Strip c m v ∧ u=Space.speed c (m+1) m m) := by
  rcases short_limit hp hn with h|⟨m,v,h⟩
  · exact ⟨0,h,le_rfl,by simp,Or.inl rfl⟩
  refine ⟨_,h.limit,?_,half h,.inr ⟨m,v,h,rfl⟩⟩
  rw [Space.speed,h.left.2,h.center.2,h.right.2]
  positivity

theorem exists_rate (hp : 2 ≤ c.p) : ∃ u, HasRate c u ∧ 0 ≤ u := by
  rcases lt_or_ge c.n (Ratio.needed c) with hn|hn
  · obtain ⟨u,hu,h,_⟩ := short hp hn
    exact ⟨u,hu,h⟩
  exact ⟨_,full_limit hn,(full c).1⟩

end Patterns.Weighted.FixedRate
