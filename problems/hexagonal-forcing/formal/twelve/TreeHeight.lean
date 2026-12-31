import Partition
import TreeStairs

/-! In a bipartite tree, trace the next fixed edge toward a fixed vertex in the left part. -/
namespace Hex.Honey.Partition
open Finset
open scoped Classical
set_option autoImplicit false
variable {X Y : Type} [Fintype X] [Fintype Y]
  {E : Finset (X × Y)} {f : X → X} {g : Y → Y} {i j : X} {t : Y}

noncomputable def distanceAt (E : Finset (X × Y)) (i : X) (z : X ⊕ Y) :=
  (bip X Y).level E (Sum.inl i) z

theorem to_left (h : (bip X Y).Connects univ E)
    (a : E.card+1=(univ : Finset (X ⊕ Y)).card)
    (s : ∀ e ∈ E, (f e.1,g e.2) ∈ E)
    (b : f i=i) (u : g t=t) :
    ∃ j, (j,t) ∈ E ∧ f j=j ∧ distanceAt E i (.inl j)<distanceAt E i (.inr t) := by
  obtain ⟨⟨j,v⟩,m,r,y,_,e,d⟩ := Hex.Net.fixed_predecessor (f:=Sum.map f g)
    (g:=Prod.map f g) h a (mem_univ (Sum.inl i : X ⊕ Y)) (mem_univ (Sum.inr t : X ⊕ Y))
    (congrArg Sum.inl b) (congrArg Sum.inr u) (fun p n => ⟨s p n,rfl,rfl⟩)
    (fun _ => mem_univ _) (by simp)
  simp [Hex.Net.Travels,bip] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨j,m,congrArg Prod.fst r,d⟩

theorem to_right (h : (bip X Y).Connects univ E)
    (a : E.card+1=(univ : Finset (X ⊕ Y)).card)
    (s : ∀ e ∈ E, (f e.1,g e.2) ∈ E)
    (b : f i=i) (v : f j=j) (n : j≠i) :
    ∃ t, (j,t) ∈ E ∧ g t=t ∧ distanceAt E i (.inr t)<distanceAt E i (.inl j) := by
  obtain ⟨⟨l,t⟩,m,r,y,_,e,d⟩ := Hex.Net.fixed_predecessor (f:=Sum.map f g)
    (g:=Prod.map f g) h a (mem_univ (Sum.inl i : X ⊕ Y)) (mem_univ (Sum.inl j : X ⊕ Y))
    (congrArg Sum.inl b) (congrArg Sum.inl v) (fun p w => ⟨s p w,rfl,rfl⟩)
    (fun _ => mem_univ _) (fun w => n (Sum.inl.inj w))
  simp [Hex.Net.Travels,bip] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨t,m,congrArg Prod.snd r,d⟩

end Hex.Honey.Partition
