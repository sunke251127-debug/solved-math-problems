import FrameReady
import JointMinimum

/-! Counts on a disk can be bounded by a finite book of representatives.
A representative need only agree on live vertices. This avoids counting
functions that differ solely on the infinite complement. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
variable {A D S T X Y : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V} {F G : State → Prop}

noncomputable section

def StateBound (P : Patch) (F : State → Prop) (k : ℕ) : Prop :=
  ∃ L : Finset State, L.card ≤ k ∧
    ∀ f, Legal P f → F f → ∃ g ∈ L, ∀ v, Live P.C v → g v=f v

def Ceiling (A : Finset Pt) (F : State → Prop) (k : ℕ) : Prop :=
  ∀ ⦃P : Patch⦄, P.C=areaOf A → Perfect P → StateBound P F k

def CapValue (S : Finset Pt) (b : Bool) (f : State) : Prop :=
  ∀ v ∈ verts S, f v=b

theorem UniformOn.solid (a : UniformOn P (verts S)) (l : Legal P f) (b : Bool) :
    CapValue S b f ∨ CapValue S (!b) f := by
  by_cases h : CapValue S b f
  · exact .inl h
  right
  unfold CapValue at h
  push Not at h
  obtain ⟨v,x,e⟩ := h
  intro w y
  rw [a f l w y v x]
  cases b <;> cases t : f v <;> simp_all

namespace StateBound

theorem join (a : StateBound P F k) (d : StateBound Q G l) (p : OverlapAt P Q U) :
    StateBound (overlay P Q U) (fun f => F f ∧ G f) (k*l) := by
  obtain ⟨L,z,r⟩ := a
  obtain ⟨M,y,s⟩ := d
  let add : State × State → State := fun x v => if Live P.C v then x.1 v else x.2 v
  refine ⟨(L ×ˢ M).image add,card_image_le.trans ?_,?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul z y
  rintro f u ⟨h,t⟩
  obtain ⟨w,n⟩ := p.legal.mp u
  obtain ⟨g,b,e⟩ := r f w h
  obtain ⟨j,c,i⟩ := s f n t
  refine ⟨_,mem_image_of_mem add (show (g,j) ∈ L ×ˢ M from mem_product.mpr ⟨b,c⟩),?_⟩
  intro v hv
  change (if Live P.C v then g v else j v)=f v
  split
  · exact e v ‹_›
  · exact i v ((live_union.mp hv).resolve_left ‹_›)

theorem either (a : StateBound P F k) (d : StateBound P G l) :
    StateBound P (fun f => F f ∨ G f) (k+l) := by
  obtain ⟨L,z,r⟩ := a
  obtain ⟨M,y,s⟩ := d
  refine ⟨L ∪ M,(card_union_le _ _).trans (Nat.add_le_add z y),?_⟩
  rintro f u (h|h)
  · obtain ⟨g,b,e⟩ := r f u h
    exact ⟨g,mem_union_left _ b,e⟩
  obtain ⟨g,b,e⟩ := s f u h
  exact ⟨g,mem_union_right _ b,e⟩

theorem complete (a : StateBound P F k) (u : ∀ f, Legal P f → F f) (p : P.C=areaOf A)
    (q : Perfect P) : (maxima A).card ≤ k := by
  rcases P with ⟨C,M⟩
  change C=_ at p
  subst C
  obtain ⟨L,z,r⟩ := a
  let extract : State → Finset V := fun g => (verts A).filter fun v => g v=v.1
  refine (card_le_card (t:=L.image extract) ?_).trans (card_image_le.trans z)
  intro X x
  have t := in_maxima.mp x
  have w := finite_read q t
  obtain ⟨g,b,e⟩ := r _ w (u _ w)
  refine mem_image.mpr ⟨g,b,?_⟩
  ext v
  change v ∈ (verts A).filter _ ↔ _
  rw [mem_filter]
  by_cases y : v ∈ verts A
  · rw [e v ((live_repr ..).mp y),truth_mem,and_iff_right y]
  exact iff_of_false (fun h => y h.1) (fun h => y ((independent_touch.mp t.1).1 h))

theorem of_patch (a : StateBound P F k) (p : P.C=areaOf A) (m : Perfect P) :
    Ceiling A F k := by
  intro Q q d
  rcases P with ⟨X,M⟩
  rcases Q with ⟨Y,N⟩
  change X=_ at p
  change Y=_ at q
  subst X
  subst Y
  obtain ⟨L,z,r⟩ := a
  refine ⟨L,z,?_⟩
  intro f h o
  obtain ⟨Z,t,e⟩ := finite_write d h
  refine r f ?_ o
  apply (finite_read m t).eqOn m
  intro v l
  exact (e v ((live_repr ..).mpr l)).symm

end StateBound
end
end Hex.Honey
