import StrictEnd

/-! Strengthening the product bound by the product of the marginal
differences. The improvement is strict on every nonempty cut. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
variable (D : World) {i : D.Area} {t : D.Gate} {S : Finset D.Area}
set_option maxHeartbeats 1200000

theorem strict_margin (w : t.val ∈ D.scope S) :
    (D.statesAt S t true).card < (D.statesAt S t false).card := by
  let R := (D.statesAt S t true).image (D.resetEnd t)
  have cnt : R.card=(D.statesAt S t true).card := by
    refine card_image_of_injOn ?_
    intro x a y b e
    funext v
    by_cases l : v=t.val
    · subst v
      exact D.same_active.mp ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
    simpa [resetEnd,l] using congrFun e v
  rw [← cnt]
  apply card_lt_card
  constructor
  · apply image_subset_iff.mpr
    intro f m
    refine mem_filter.mpr ⟨D.reset_safe w (mem_filter.mp m).1,?_⟩
    simp [D.when_cold,lit,resetEnd]
  intro y
  let g := fun b => if b ∈ D.scope S then (!D.hue t.val) else false
  have z (b) (m : b ∈ D.scope S) : g b=(!D.hue t.val) := if_pos m
  have a : g ∈ D.forms S := by
    refine D.in_forms.mpr ⟨?_,fun _ e => if_neg e⟩
    intro i v x p b q _
    rw [z _ (D.in_scope.mpr ⟨i,v,p⟩),z _ (D.in_scope.mpr ⟨i,v,q⟩)]
    exact id
  have b : g ∈ D.statesAt S t false := mem_filter.mpr ⟨a,D.when_cold.mpr (by simp [lit,z _ w])⟩
  obtain ⟨f,m,e⟩ := mem_image.mp (y b)
  obtain ⟨u,l,n,p⟩ := D.active_obstruction w m
  have k := congrFun e u
  rw [resetEnd,if_neg n,z _ l,p] at k
  simp at k


noncomputable def bias (S : Finset D.Area) (t : D.Gate) :=
  (D.statesAt S t false).card-(D.statesAt S t true).card

theorem bias_pos (w : t.val ∈ D.scope S) : 1 ≤ D.bias S t :=
  Nat.sub_pos_of_lt (D.strict_margin w)

theorem contact_exact (m : i ∈ S) (v : D.ties S i={t}) :
    (D.forms (S.erase i)).card*(D.rows i).card+D.bias (S.erase i) t*D.bias {i} t =
      2*(D.forms S).card := by
  have u : t.val ∈ D.sites i ∩ D.scope (S.erase i) := by rw [D.leaf_scope v];simp
  obtain ⟨p,q⟩ := mem_inter.mp u
  have b : t.val ∈ D.scope {i} := by simpa [scope] using p
  have f := D.margin_le q
  have g := D.margin_le b
  rw [D.contact_sum m v,← D.margins _ t,rows,← D.margins {i} t]
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le f
  obtain ⟨s,w⟩ := Nat.exists_eq_add_of_le g
  rw [bias,bias,h,w,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  simp only [add_mul,mul_add,two_mul]
  omega

theorem contact_strict (m : i ∈ S) (v : D.ties S i={t}) :
    (D.forms (S.erase i)).card*(D.rows i).card < 2*(D.forms S).card := by
  have u : t.val ∈ D.sites i ∩ D.scope (S.erase i) := by rw [D.leaf_scope v];simp
  obtain ⟨p,q⟩ := mem_inter.mp u
  have b : t.val ∈ D.scope {i} := by simpa [scope] using p
  rw [← D.contact_exact m v]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (D.bias_pos q) (D.bias_pos b))

end Hex.Honey.World
