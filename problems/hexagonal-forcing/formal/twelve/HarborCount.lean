import HarborWindows

/-! Sum the full coefficient directly from the global windows. The Boolean records membership of the future attachment point. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

abbrev Test := ℕ → Bool → ℕ

noncomputable def score (A X : Finset Pt) (o : Pt) (f : Test) : ℕ :=
  ∑ p ∈ spots A X, f (basin A X p).card (decide (o ∈ basin A X p))

noncomputable def away (A : Finset Pt) (o : Pt) := (windows A).filter fun X => o ∉ X

noncomputable def entry (A : Finset Pt) (o : Pt) (f : Test) :=
  ∑ X ∈ away A o, score A X o f

def hit (m : ℕ) : Test := fun n _ => if n=m then 1 else 0

theorem Good.census (a : Good A) (o : Pt) (m : ℕ) :
    (read A m).card=∑ X ∈ windows A, score A X o (hit m) := by
  obtain ⟨D,rfl,k,hk,a⟩ := a.world
  rw [exact_count hk a,← indexed_count hk a]
  have b : ∀ s : Finset Anchor, (s.filter (fun r => (detach D.A r).card=m)).card=
      ∑ r ∈ s, (if (detach D.A r).card=m then 1 else 0 : ℕ) := by
    intro s
    rw [← sum_filter]
    simp
  rw [b]
  have w : anchors D.A=(windows D.A).biUnion
      (fun X => (spots D.A X).image (fun p => (X,p))) := by
    ext ⟨X,p⟩
    simp only [anchor_iff,Contact,mem_biUnion,win,mem_image,Prod.mk.injEq]
    constructor
    · exact fun b => ⟨X,b.1,p,b.2,rfl,rfl⟩
    rintro ⟨U,i,q,j,rfl,rfl⟩
    exact ⟨i,j⟩
  rw [w,sum_biUnion]
  · apply sum_congr rfl
    intro X _
    rw [sum_image]
    · rfl
    exact fun p _ q _ h => (Prod.mk.inj h).2
  intro X _ Y _ n
  apply disjoint_left.mpr
  intro x h g
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  obtain ⟨q,_,e⟩ := mem_image.mp g
  exact n (Prod.mk.inj e).1.symm

theorem Good.single (a : Good A) (w : X ∈ windows A) (g : o ∈ X) (m : ℕ) :
    (read A m).card=score A X o (hit m)+entry A o (hit m) := by
  have h : windows A=insert X (away A o) := by
    ext Y
    rw [mem_insert,away,mem_filter]
    constructor
    · intro t
      by_cases b : o ∈ Y
      · exact .inl (a.unique t w b g)
      exact .inr ⟨t,b⟩
    rintro (rfl|t)
    · exact w
    exact t.1
  rw [a.census o,h,sum_insert]
  · rfl
  exact fun b => (mem_filter.mp b).2 g

end Harbors

end Hex.Honey
