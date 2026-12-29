import Pendant

/-! Contract disjoint connected branches. The weight at a retained cell is the size of its whole fibre. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Pendants
variable {A B K S T U V X Y : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt}


def fibre (A : Finset Pt) (π : Pt → Pt) (x : Pt) := A.filter fun y => π y=x

theorem in_fibre : y ∈ fibre A π x ↔ y ∈ A ∧ π y=x := mem_filter

structure Spread (A K : Finset Pt) (π : Pt → Pt) (w : Pt → ℕ) : Prop where
  sub : K ⊆ A
  linked : Meets K
  onto : ∀ x ∈ A, π x ∈ K
  fix : ∀ x ∈ K, π x=x
  connected : ∀ x ∈ K, Meets (fibre A π x)
  weight : ∀ x ∈ K, (fibre A π x).card=w x
  separate : ∀ x ∈ A, ∀ y ∈ A, Adj x y → π x≠π y → x ∈ K

theorem Spread.own (a : Spread A K π w) (i : x ∈ K) : x ∈ fibre A π x :=
  in_fibre.mpr ⟨a.sub i,a.fix x i⟩

theorem Spread.fixed (a : Spread A K π w) (g : Pendant A U p) (i : x ∈ U) (j : x ∈ K)
    (m : y ∈ U) : π y ∈ U ∩ K := by
  refine mem_inter.mpr ⟨?_,a.onto y (g.sub m)⟩
  apply g.linked (fun r => π r ∈ U) _ x i (by rw [a.fix x j];exact i) y m
  intro r s t n d w
  by_cases e : π t=π r
  · rwa [e]
  rw [a.fix _ (a.separate _ (g.sub n) _ (g.sub s) d.symm e)]
  exact n

theorem Spread.includes (a : Spread A K π w) (g : Pendant A U p) (m : p ∈ K)
    (j : x ∈ U ∩ K) : fibre A π x ⊆ U := by
  obtain ⟨h,t⟩ := mem_inter.mp j
  apply g.enter (a.connected x t) (filter_subset _ _) (a.own t) h
  intro u
  exact g.omitP (((a.fix p m).symm.trans (in_fibre.mp u).2).symm ▸ h)

theorem Spread.volume (a : Spread A K π w) (g : Pendant A U p) (m : p ∈ K)
    (i : x ∈ U) (j : x ∈ K) : U.card=∑ y ∈ U ∩ K, w y := by
  have r : U=(U ∩ K).biUnion (fibre A π) := by
    refine Subset.antisymm ?_ ?_
    · exact fun y v => mem_biUnion.mpr ⟨_,a.fixed g i j v,in_fibre.mpr ⟨g.sub v,rfl⟩⟩
    intro y s
    obtain ⟨t,u,v⟩ := mem_biUnion.mp s
    exact a.includes g m u v
  have f : Set.PairwiseDisjoint (↑(U ∩ K : Finset Pt)) (fibre A π) := by
    intro y _ z _ n
    exact disjoint_left.mpr fun _ u v => n ((in_fibre.mp u).2.symm.trans (in_fibre.mp v).2)
  calc
    U.card = ((U ∩ K).biUnion (fibre A π)).card := congrArg card r
    _ = _ := by
      rw [card_biUnion f]
      exact sum_congr rfl fun y u => a.weight y (mem_inter.mp u).2

end Pendants
end Hex.Honey
