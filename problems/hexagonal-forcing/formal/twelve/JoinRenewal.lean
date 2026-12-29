import RenewArm

/-! Compose the conditional inequality for a two-ended block with an
arbitrary branch. Only the block nearest to the centre has a new input. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}

theorem Renewal.join (a : Renewal S X T k) (b : BranchCredit T Y true l)
    (sep : Apart ((S ∪ X) \ T) Y) : BranchCredit S (X ∪ Y) true (k+l) := by
  obtain ⟨P,W,p,pf,e,s,d,u,m,h,z,c⟩ := a.witness
  obtain ⟨Q,q,qf,t,r⟩ := b.witness
  have sub : T ⊆ S ∪ X := a.sub.trans subset_union_right
  have common := CommonDisk.meet a.last sub sep
  have flat := common.join a.flat b.flat
  have eq : S ∪ X ∪ (T ∪ Y)=S ∪ (X ∪ Y) := by
    rw [← union_assoc (S ∪ X) T,union_eq_left.mpr sub,union_assoc]
  rw [eq] at flat
  have o := common.overlap_at p q pf qf h t
  have oe := overlay_cells (U:=verts T) p q
  rw [eq] at oe
  refine ⟨flat,disjoint_union_right.mpr ⟨a.clear,?_⟩,_,oe,o.perfect,?_,?_⟩
  · exact (disjoint_patch b.clear sep).mono_left subset_union_left
  · intro f v w x y l
    exact u _ (o.legal.mp v).1 _ (e x) _ (e l)
  refine release_end e (fun v g => live_union.mpr (.inl (s _ (e g)))) (o.permit_next m s d) ?_
  intro f g L n
  obtain ⟨i,j⟩ := o.legal.mp g
  exact o.add_at g z (c f i) (r f j) s d L (by omega)

end Hex.Honey
