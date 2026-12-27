import Patterns.SmallSignLast

/-!
# A negative coefficient at every positive odd degree

Let the width p be at least five. Choose the length so that a
center using m dimers has p−3 unused steps. The left neighbor
can use one extra dimer even in the presence of a boundary step.
The conclusion concerns the ordinary determinant, not the
comparison with the moving reference.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open Axis Joint

variable {c : Center} {m : ℕ}

theorem position (hp : 5 ≤ c.p) (hr : 2*m+3 ≤ R c)
    (hn : c.n = c.k+degreeShift c+R c+(c.p-2)*m+(c.p-3)) :
    Space.Strip c m 1 := by
  exact ⟨hp,hr,le_rfl,by omega,by unfold R at hn; omega⟩

theorem left_top (h : Space.Strip c m 1) : Space.Top c (c.k-1) (m+1) := by
  have hp := h.wide
  have hs := h.slots
  have hn := h.length
  have hb := Space.boundary_le c
  have hk := c.hk
  refine ⟨?_,h.left.1⟩
  rw [Space.coeff_iff c (by omega),Nat.mul_succ (c.p-2)]
  split <;> omega

theorem right_top (h : Space.Strip c m 1) : Space.Top c (c.k+1) m := by
  have hp := h.wide
  have hs := h.slots
  have hn := h.length
  refine ⟨?_,h.right.1⟩
  rw [Space.coeff_iff c (by omega),if_neg (by omega)]
  omega

theorem negative (hp : 5 ≤ c.p) (hr : 2*m+3 ≤ R c)
    (hn : c.n = c.k+degreeShift c+R c+(c.p-2)*m+(c.p-3)) :
    2*m+1 < R c ∧ Space.Top c c.k m ∧ det c (2*(m:ℤ)+1) < 0 ∧
      ∀ i : ℤ, 2*(m:ℤ)+1 < i → det c i = 0 := by
  have h := position hp hr hn
  have h₀ := h.center.1
  exact ⟨by omega,h₀,(last_det (left_top h) h₀.bound (right_top h)).2,
    fun _ hi => after_last h.left.1 h₀.bound h.right.1 hi⟩

theorem every_split (u v : Bool) (a b k m : ℕ) (hp : 5 ≤ a+b) (hk : 2*m+3 ≤ k) :
    ∃ c : Center, c.base=u ∧ c.start=v ∧ c.a=a ∧ c.b=b ∧ c.k=k ∧
      2*m+1 < R c ∧ Space.Top c c.k m ∧ det c (2*(m:ℤ)+1) < 0 ∧
      ∀ i : ℤ, 2*(m:ℤ)+1 < i → det c i = 0 := by
  let d : Center := ⟨u,v,a,b,1,k,by omega,le_rfl,by omega⟩
  let n := k+degreeShift d+R d+(a+b-2)*m+(a+b-3)
  let c : Center := {d with n:=n,hn:=by unfold n; omega}
  refine ⟨c,rfl,rfl,rfl,rfl,rfl,negative (c:=c) (m:=m) hp ?_ rfl⟩
  exact hk.trans (Nat.le_add_right k (rowShift c))

end Patterns.Weighted.SmallSign
