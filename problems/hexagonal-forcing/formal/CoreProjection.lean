import Components
import DeepCells

/-! Projection of boundaries to a set of independent coordinates. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

open scoped symmDiff

theorem projected_rank (T : Finset Seg)
    (s : ∀ e ∈ F, ∃ D ⊆ S, rim D \ T={e}) : F.card ≤ S.card := by
  have all (L : Finset Seg) (b : L ⊆ F) : ∃ D ⊆ S, rim D \ T=L := by
    induction L using Finset.induction_on with
    | empty => exact ⟨∅,empty_subset _,by simp⟩
    | @insert e L n ih =>
      obtain ⟨a,c⟩ := insert_subset_iff.mp b
      obtain ⟨X,x,u⟩ := s _ a
      obtain ⟨Y,y,v⟩ := ih c
      refine ⟨X ∆ Y,Net.xor_subset x y,?_⟩
      rw [rim_diff]
      ext d
      have i := Finset.ext_iff.mp u d
      have j := Finset.ext_iff.mp v d
      simp only [mem_sdiff,mem_singleton,mem_insert,mem_symmDiff] at i j ⊢
      grind
  have sub : F.powerset ⊆ S.powerset.image (fun D => rim D \ T) := by
    intro L l
    obtain ⟨D,t,m⟩ := all _ (mem_powerset.mp l)
    exact mem_image.mpr ⟨D,mem_powerset.mpr t,m⟩
  have b := (card_le_card sub).trans card_image_le
  rwa [card_powerset,card_powerset,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at b

theorem restrict_rim (z : Zone A) (s : S ⊆ A) : rim (S ∩ z.val) ⊆ rim S := by
  intro e m
  obtain ⟨p,h,i,no,rfl⟩ := mem_rim.mp m
  obtain ⟨u,t⟩ := mem_inter.mp h
  refine mem_rim.mpr ⟨p,u,i,?_,rfl⟩
  intro n
  obtain ⟨y,b⟩ := zone_here (s n)
  have q : z=y := (regions A).unique_adj t b ⟨i,rfl⟩
  exact no (mem_inter.mpr ⟨n,q.symm ▸ b⟩)

theorem zone_hit (z : Zone A) (s : S ⊆ A) (m : v ∈ verts S) (n : v ∈ verts z.val) :
    (S ∩ z.val).Nonempty := by
  obtain ⟨p,b,c⟩ := mem_verts.mp m
  obtain ⟨y,t⟩ := zone_here (s b)
  have q : z=y := (regions A).unique n (mem_verts.mpr ⟨p,t,c⟩)
  exact ⟨p,mem_inter.mpr ⟨b,q.symm ▸ t⟩⟩

end Hex.Honey
