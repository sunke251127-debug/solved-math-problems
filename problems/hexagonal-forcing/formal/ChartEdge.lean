import Symmetry
import ChartVertex

/-! Charts preserve the uncoloured graph as well as exterior walks. -/
namespace Hex.Honey
open Finset

def Touch (A : Finset Pt) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e ∈ edges A, net.hit u e ∧ net.hit v e

theorem touch_edge_iff {A : Finset Pt} {u v : V} :
    Touch A u v ↔ ∃ p q, Edge (· ∈ A) p q ∧
      ((u=B p ∧ v=W q) ∨ (u=W q ∧ v=B p)) := by
  constructor
  · rintro ⟨n,⟨p,q⟩,m,l,r⟩
    refine ⟨_,_,(edge_repr ..).mp m,?_⟩
    change B p=u ∨ W q=u at l
    change B p=v ∨ W q=v at r
    rcases l with rfl|rfl <;> rcases r with rfl|rfl <;> simp_all
  · rintro ⟨p,q,g,e⟩
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨by simp [B,W],(p,q),(edge_repr ..).mpr g,.inl rfl,.inr rfl⟩
    · exact ⟨by simp [B,W],(p,q),(edge_repr ..).mpr g,.inr rfl,.inl rfl⟩

namespace Chart
variable {c : Bool} (F : Chart c) {A : Finset Pt} {u v : V} {p q : Pt} {i : I}

theorem unpoint (v : V) : F.inverse.point (F.point v)=v := by
  apply star3_inj
  rw [F.inverse.star3_image,F.star3_image,image_image]
  simp [Function.comp_def,F.undo]

theorem repoint (v : V) : F.point (F.inverse.point v)=v := by
  apply star3_inj
  rw [F.star3_image,F.inverse.star3_image,image_image]
  simp [Function.comp_def,F.redo]

theorem unimage (A : Finset Pt) : (A.image F.f).image F.inverse.f=A := by
  rw [image_image]
  simp [Function.comp_def,F.undo]

theorem outside (a : OutsideWalk A p q) : OutsideWalk (A.image F.f) (F.f p) (F.f q) := by
  induction a with
  | start n => exact .start (by simpa [F.inj.eq_iff] using n)
  | step h e n ih =>
    refine .step ih (F.adj e) ?_
    simpa [F.inj.eq_iff] using n

theorem hex (h : Hexagonal A) : Hexagonal (A.image F.f) := by
  refine ⟨h.1.image _,?_,?_⟩
  · intro P step x m a y n
    obtain ⟨x,g,rfl⟩ := mem_image.mp m
    obtain ⟨y,u,rfl⟩ := mem_image.mp n
    exact h.2.1 (fun z => P (F.f z)) (fun _ i _ j e => step _ (mem_image_of_mem _ i)
      _ (mem_image_of_mem _ j) (F.adj e)) x g a y u
  · intro p m D
    obtain ⟨p,rfl⟩ := F.onto p
    obtain ⟨q,g,a⟩ := h.2.2 p (fun n => m (mem_image_of_mem _ n)) (D.image F.inverse.f)
    exact ⟨_,fun w => g (mem_image.mpr ⟨_,w,F.undo q⟩),F.outside a⟩

theorem hit (a : net.hit v (side p i)) : net.hit (F.point v) (side (F.f p) (F.d i)) := by
  rw [side_hit] at a ⊢
  have go (j : I) (h : F.d i=F.a j ∨ F.d i=F.a j+1) :
      corner (F.f p) (F.d i)=F.point (corner p j) ∨
      corner (F.f p) (F.d i-1)=F.point (corner p j) := by
    rw [F.point_corner]
    rcases h with h|h
    · exact .inl (congrArg _ h)
    · right;rw [h,show ∀ j : I, j+1-1=j by decide +kernel]
  rcases a with rfl|rfl
  · exact go _ ((F.angle i).imp And.left And.left)
  have u := F.angle (i-1)
  rw [show ∀ j : I, j-1+1=j by decide +kernel] at u
  exact go _ ((u.symm).imp And.right And.right)

theorem touch (h : Touch A u v) : Touch (A.image F.f) (F.point u) (F.point v) := by
  obtain ⟨n,e,m,a,b⟩ := h
  obtain ⟨p,t,g⟩ := mem_edges.mp m
  obtain ⟨i,rfl⟩ := mem_sides.mp g
  exact ⟨fun q => n (F.point_inj q),_,has_edge (mem_image_of_mem F.f t) _,F.hit a,F.hit b⟩

theorem reflect_touch (h : Touch (A.image F.f) (F.point u) (F.point v)) : Touch A u v := by
  simpa only [F.unpoint,F.unimage] using F.inverse.touch h

end Chart
end Hex.Honey
