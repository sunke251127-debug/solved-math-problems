import Patterns.ManyRootsComparison
import Patterns.SmallSignConstant

/-!
# Two positive simple roots at all widths at least six

At the stated integer length, the ordinary determinant of
the three word counts is a positive multiple of two distinct
linear factors. The two roots straddle the coefficient ratio.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Axis DimerSign

variable {c : Center}

def Two (c : Center) : Prop :=
  0 < c.row 0 c.k ∧ 0 < (slots c:ℝ) ∧
  ∃ s t : ℝ, 0 < s ∧ s < pick c.n (total c)/(slots c:ℝ) ∧
    pick c.n (total c)/(slots c:ℝ) < t ∧
    ∀ z : ℝ, 0 ≤ z → wordDet c z = (slots c:ℝ)^2*(z-s)*(z-t)

theorem FamilyAt.two (h : FamilyAt c) : Two c := by
  have hm : 0 < c.row 0 c.k := by
    rw [h.middle le_rfl,mul_zero,add_zero]
    exact h.positive
  have hc := SmallSign.word_zero hm
  rw [wordDet,h.middle le_rfl,h.left le_rfl,h.right le_rfl,mul_zero,mul_zero,add_zero,add_zero] at hc
  obtain ⟨s,t,hs,h₁,h₂,hf⟩ := determinant_test h.slots_pos h.positive hc h.margin
  refine ⟨hm,h.slots_pos,s,t,hs,h₁,h₂,fun z hz => ?_⟩
  rw [wordDet,h.middle hz,h.left hz,h.right hz,hf z]

theorem all_pairs (u v : Bool) (a b k : ℕ) (hp : 6 ≤ a+b) (hk : 11 ≤ k) :
    ∃ c : Center, c.base=u ∧ c.start=v ∧ c.a=a ∧ c.b=b ∧ c.k=k ∧
      c.n=total c+(c.p-2) ∧ Two c := by
  let d : Center := ⟨u,v,a,b,1,k,by omega,le_rfl,by omega⟩
  let n := total d+(a+b-2)
  let c : Center := {d with n:=n,hn:=by unfold n; omega}
  have h : FamilyAt c := ⟨hp,hk,rfl⟩
  exact ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,h.two⟩

theorem Two.zeros (h : Two c) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧
      ∀ z : ℝ, 0 ≤ z → (wordDet c z=0 ↔ z=s ∨ z=t) := by
  obtain ⟨_,hb,s,t,hs,h₁,h₂,hf⟩ := h
  refine ⟨s,t,hs,h₁.trans h₂,fun z hz => ?_⟩
  rw [hf z hz]
  have he := (sq_pos_of_pos hb).ne'
  rw [mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,or_iff_right he]

end Patterns.Weighted.ManyRoots
