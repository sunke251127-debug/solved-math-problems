import Signal

/-! Any nonzero residue is visible five columns from the left.
Every finished step has a different column count on the right. -/
namespace Hex.Honey.Charge
open Finset Series
variable {A C : Finset Pt} {P : Plate} {r : ℕ} {w d l x : ℤ}

theorem at_left (s : Series.Guard P 0 true) (A : Finset Pt) (a : x ≤ 0) :
    column A x=column (P.put A) (x-P.w) := by
  apply card_bij (fun q _ => q-P.exit)
  · intro q e
    obtain ⟨m,h⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨(s.tail (h.trans_le a)).mpr m,by simp [Plate.exit,h]⟩
  · intro _ _ _ _ h
    exact sub_left_inj.mp h
  intro q e
  obtain ⟨m,h⟩ := mem_filter.mp e
  have y : (q+P.exit).1=x := by simp [Plate.exit,h]
  exact ⟨_,mem_filter.mpr ⟨(s.tail (y.trans_le a)).mp (by simpa),y⟩,add_sub_cancel_right ..⟩

theorem at_right (a : Framed A w d l) (b : -P.w<x) :
    column (P.put A) x=column P.body x := by
  apply congrArg Finset.card
  ext p
  rw [mem_filter,mem_filter]
  exact and_congr_left (fun h => head a (b.trans_eq h.symm))

theorem count_back (a : Backward A C w) (x : ℤ) :
    column A x=column C (-w-x) := by
  obtain ⟨_,F,rfl,h⟩ := a
  apply card_bij (fun q _ => F.f q)
  · intro q e
    obtain ⟨m,y⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨mem_image_of_mem _ m,by rw [h,y]⟩
  · intro _ _ _ _ e
    exact F.inj e
  intro v e
  obtain ⟨m,y⟩ := mem_filter.mp e
  obtain ⟨q,g,rfl⟩ := mem_image.mp m
  rw [h] at y
  exact ⟨_,mem_filter.mpr ⟨g,by omega⟩,rfl⟩

namespace Atlas
variable (D : Atlas r) {W V : Signal r}

theorem left_mark (hr : 0<r) (W : Signal r) :
    column (D.draw W) (-D.span W+5) ≠ 4 := by
  induction W with
  | beginAt i => exact (D.first.spec i).check.2.2.2.2.2 hr
  | add i W ih =>
    have h := (D.geometry W).2.2.2
    rw [draw,span,show -(D.span W+(D.step.tile i).w)+5=(-D.span W+5)-(D.step.tile i).w by omega,
      ← at_left (D.step.spec i).check.1 _ (by omega)]
    exact ih

theorem right_mark (h : 0<W.len) : column (D.draw W) (-5) = 4 := by
  cases W with
  | beginAt a => simp [Signal.len] at h
  | add i W =>
    have v := D.step.spec i
    have w := v.check.2.2.2.1
    rw [draw,at_right (D.geometry W).1 (by omega)]
    exact v.check.2.2.2.2.1

theorem residue_inj (hr : 0<r) (h : 0<W.len) (e : W.len=V.len)
    (g : Congruent (D.draw W) (D.draw V)) : W=V := by
  rcases ((D.broad h).sign (D.broad (e ▸ h)) g).2 with a|a
  · exact D.decode h e a
  have y := count_back a (-D.span W+5)
  rw [show -D.span W-(-D.span W+5)= -5 by omega,D.right_mark (e ▸ h)] at y
  exact (D.left_mark hr W y).elim

end Atlas
end Hex.Honey.Charge
