import ClipTargets
import LeafCases

/-! Clipping changes neither the edge nor the vertex intersection
with an end. Euler characteristic therefore gives a hole-free patch. -/
namespace Hex.Honey
open Finset

theorem contact_join {A B : Finset Pt} (d : Disjoint A B) :
    joinN A (contact B A)=joinN A B := by
  have shared {p q : Pt} {v : V} (m : p ∈ A) (n : q ∈ B)
      (a : v ∈ corners p) (b : v ∈ corners q) : q ∈ contact B A :=
    in_contact.mpr ⟨n,p,m,(share_corner b a).resolve_left
      (fun e => disjoint_left.mp d m (e ▸ n))⟩
  have v : verts A ∩ verts (contact B A)=verts A ∩ verts B := by
    apply Subset.antisymm (inter_subset_inter (Subset.refl _) (verts_mono (filter_subset ..)))
    intro v w
    obtain ⟨a,b⟩ := mem_inter.mp w
    obtain ⟨p,m,t⟩ := mem_verts.mp a
    obtain ⟨q,n,u⟩ := mem_verts.mp b
    exact mem_inter.mpr ⟨a,mem_verts.mpr ⟨q,shared m n t u,u⟩⟩
  have e : edges A ∩ edges (contact B A)=edges A ∩ edges B := by
    apply Subset.antisymm (inter_subset_inter (Subset.refl _) (edges_mono (filter_subset ..)))
    intro e w
    obtain ⟨a,b⟩ := mem_inter.mp w
    obtain ⟨p,m,t⟩ := mem_edges.mp a
    obtain ⟨q,n,u⟩ := mem_edges.mp b
    exact mem_inter.mpr ⟨a,mem_edges.mpr ⟨q,shared m n (sides_ends t).1 (sides_ends u).1,u⟩⟩
  rw [joinN,joinN,tips,tips,segs,segs,v,e]

theorem Sector.truncated_flat {Y : Type} [Fintype Y] (Q : Sector Y) (h : Q.Compact) :
    Flat (Q.A ∪ Q.visible) := by
  have m : Meets (Q.A ∪ Q.visible) := by
    rw [← Q.clipped_all h]
    refine (Q.clipped h).stays Q.flat.linked ?_
    intro i _
    obtain ⟨p,a,b⟩ := Q.chosen i.property
    obtain ⟨q,m,t⟩ := degree_pos.mp (Q.tag.mp b)
    exact ⟨p,a,q,in_contact.mpr ⟨m,p,a,t.symm⟩,t⟩
  have d := Q.band_dis.mono_right Q.visible_sub
  have y : joinN Q.A Q.visible=Q.qnum := by
    rw [← Q.clipped_all h] at d ⊢
    rw [(Q.clipped h).joined d]
    have g (i : Q.near) (_ : i ∈ univ) : joinN Q.A ((Q.clipped h).set i)=1 :=
      (contact_join (Q.apart _)).trans (Q.one _ (Q.near_iff.mp i.property))
    rw [sum_congr rfl g]
    simp [qnum]
  apply (flat_iff (Q.flat.non.mono subset_union_left) m).mpr
  have r := join_chi d
  rw [y,Q.flat.chi_eq,(Q.visible_count h).2] at r
  omega

namespace World
open scoped Classical
variable (D : World) {k : ℕ} {i : D.Area}

theorem clipped_optimal (hk : 3 ≤ k) (a : Optimal D.A k)
    {p : ℕ} (hp : 3 ≤ p) (m : D.target i=(p:ℤ)) (z : (D.clip i).card=H p) :
    Optimal (D.clip i) p := by
  have h := D.optimal_compact hk a i
  have l := D.clip_lower hk a h
  have x : Hexagonal (D.clip i) := flat_iff_holeFree.mp ((D.sector i).truncated_flat h)
  have y := D.clip_perfect h
  have bound := (answer (forcing (D.clip i)) (H p)).mp ⟨D.clip i,z,x,y,rfl⟩
  have := ceil_formula hp
  rw [formula] at bound
  simp only [sizeFormula,show p ≠ 0 by omega,show p ≠ 1 by omega,show p ≠ 2 by omega,if_false] at bound
  exact ⟨x,y,by omega,z⟩

theorem six_optimal (hk : 3 ≤ k) (a : Optimal D.A k) (u : D.StandardSix i) :
    Optimal (D.clip i) 3 := by
  have h := D.optimal_compact hk a i
  have b := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at b
  have q := u.1
  have d := u.2.1
  refine D.clipped_optimal hk a le_rfl ?_ ?_
  · rw [target,sum_congr rfl (u.2.2 true).2,sum_const,(u.2.2 true).1]
    decide
  rw [(D.clip_card h).2,formula,show sizeFormula 3=22 by decide]
  omega

end World
end Hex.Honey
