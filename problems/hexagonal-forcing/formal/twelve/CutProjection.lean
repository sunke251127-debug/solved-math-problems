import CutSpread

/-! Any branch meeting the core projects to one on the core. Its weight and the two local contacts are preserved. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Pendants
variable {A B K S T U V X Y : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt}


theorem Spread.anchor (a : Spread A K π w) (g : Pendant A U p)
    (i : x ∈ U) (j : x ∈ K) (small : ∀ y ∈ K, U.card+w y<A.card) : p ∈ K := by
  by_contra m
  have f := g.enter a.linked a.sub j i m
  have t := a.onto _ g.outside
  have r : A ⊆ U ∪ fibre A π (π p) := by
    intro y n
    by_cases u : π p=π y
    · exact mem_union_right _ (in_fibre.mpr ⟨n,u.symm⟩)
    have l := a.onto y n
    exact mem_union_left _ (g.enter (a.connected _ l) (filter_subset _ _) (a.own l) (f l)
      (fun b => u (in_fibre.mp b).2) (in_fibre.mpr ⟨n,rfl⟩))
  have o := (card_le_card r).trans (card_union_le _ _)
  rw [a.weight _ t] at o
  exact (small _ t).not_ge o

theorem Spread.project (a : Spread A K π w) (g : Pendant A U p) (m : p ∈ K)
    (i : x ∈ U) (j : x ∈ K) : Pendant K (U ∩ K) p := by
  refine ⟨inter_subset_right,m,fun h => g.omitP (mem_inter.mp h).1,?_,?_,?_⟩
  · intro P step v s f z t
    obtain ⟨u,n⟩ := mem_inter.mp s
    obtain ⟨k,l⟩ := mem_inter.mp t
    have b : P (π z) := by
      apply g.linked (fun y => P (π y)) _ v u (by rw [a.fix _ n];exact f) z k
      intro y hy r hr d prev
      by_cases e : π y=π r
      · rwa [← e]
      have q := a.separate _ (g.sub hy) _ (g.sub hr) d e
      have h := a.separate _ (g.sub hr) _ (g.sub hy) d.symm (Ne.symm e)
      rw [a.fix _ q] at prev
      rw [a.fix _ h]
      exact step y (mem_inter.mpr ⟨hy,q⟩) r (mem_inter.mpr ⟨hr,h⟩) d prev
    rwa [a.fix _ l] at b
  · exact fun y h z n d l => g.boundary _ (mem_inter.mp h).1 _ (a.sub n) d
      (fun k => l (mem_inter.mpr ⟨k,n⟩))
  have keep (v) (s : v ∈ U) (d : Adj p v) : v ∈ K := by
    apply a.separate _ (g.sub s) _ g.outside d.symm
    intro r
    have t := (mem_inter.mp (a.fixed g i j s)).1
    rw [r,a.fix _ m] at t
    exact g.omitP t
  obtain ⟨v,r,z,t,n,h,l,u⟩ := g.mouth
  have vK := keep v r h
  have zK := keep z t l
  refine ⟨v,mem_inter.mpr ⟨r,vK⟩,z,mem_inter.mpr ⟨t,zK⟩,n,h,l,?_⟩
  rcases u with b|b|⟨y,s,d,e⟩
  · exact .inl (fun _ q => b _ (mem_inter.mp q).1)
  · exact .inr (.inl (fun _ q => b _ (mem_inter.mp q).1))
  refine .inr (.inr ⟨y,mem_inter.mpr ⟨s,?_⟩,d,e⟩)
  by_cases k : π y=π v
  · apply a.separate _ (g.sub s) _ (g.sub t) e.symm
    rw [k,a.fix _ vK,a.fix _ zK]
    exact n
  exact a.separate _ (g.sub s) _ (g.sub r) d.symm k

end Pendants
end Hex.Honey
