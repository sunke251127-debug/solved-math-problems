import NonaTransport
import CorePorts

/-! Transport the one-sided lower bound across a rigid terminal patch. Every query on that patch can be charged to one common vertex. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

variable {P Q : Patch} {U Z : Finset V} {b : Bool}

theorem OverlapAt.rigid (a : OverlapAt P Q U) (n : U.Nonempty)
    (v : ∀ i ∈ Z, Live Q.C i)
    (w : ∀ f, Legal Q f → ∀ i, Live Q.C i → ∀ j, Live Q.C j → f i=f j)
    (l : OpenCost P U b k) :
    UniformOn (overlay P Q U) Z ∧ OpenCost (overlay P Q U) Z b k := by
  obtain ⟨o,m⟩ := n
  obtain ⟨op,oq⟩ := (a.common o).mpr m
  refine ⟨fun f y i s j t => w f (a.legal.mp y).2 _ (v i s) _ (v j t),?_⟩
  intro f h S r
  obtain ⟨i,j⟩ := a.legal.mp h
  let pin := fun x => if Live Q.C x then o else x
  obtain ⟨z,u,c,⟨y,t,e⟩,d⟩ := l f i (S.image pin) (card_image_le.trans_lt r)
  let g : State := fun x => if Live Q.C x then z o else z x
  have q (x) (s : Live Q.C x) : g x=z o := if_pos s
  have p (x) (s : Live P.C x) : g x=z x := by
    by_cases h : Live Q.C x
    · have xU := (a.common x).mp ⟨s,h⟩
      rw [q x h]
      rcases d with d|d
      · rw [d o m,d x xU,w f j o oq x h]
      rw [d o m,d x xU]
    exact if_neg h
  refine ⟨g,a.legal.mpr ⟨u.eqOn a.lp p,(legal_const Q (z o)).eqOn a.rp q⟩,?_,
    ⟨y,live_union.mpr (.inl t),by rw [p y t];exact e⟩,?_⟩
  · intro x s l
    have mem := mem_image_of_mem pin s
    unfold pin at mem
    by_cases hx : Live Q.C x
    · rw [if_pos hx] at mem
      rw [q x hx,c _ mem op,w f j o oq x hx]
    rw [if_neg hx] at mem
    exact (p x ((live_union.mp l).resolve_right hx)).trans (c _ mem ((live_union.mp l).resolve_right hx))
  rcases d with d|d
  · left
    intro x s
    rw [q x (v x s),d _ m,w f j o oq x (v x s)]
  exact .inr fun x s => (q x (v x s)).trans (d _ m)

structure RigidPatch (A : Finset Pt) : Prop where
  flat : Flat A
  solid : ∃ Q : Patch, Q.C=areaOf A ∧ Perfect Q ∧
    ∀ f, Legal Q f → ∀ i, Live Q.C i → ∀ j, Live Q.C j → f i=f j

structure ResetCost (S X : Finset Pt) (b : Bool) (k : ℕ) : Prop where
  flat : Flat (S ∪ X)
  clear : Disjoint S X
  witness : ∃ P : Patch, P.C=areaOf (S ∪ X) ∧ Perfect P ∧
    Permits P (verts S) b ∧ OpenCost P (verts S) b k

end Hex.Honey
