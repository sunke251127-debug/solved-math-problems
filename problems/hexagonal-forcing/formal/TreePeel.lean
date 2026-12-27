import AreaLeaves

/-! A reduction by one six-end region and its unique remaining hub.
We retain a specified original leaf as root, so the last evaluation
uses exactly one incoming vector. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j x : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area} {r : D.Area}

noncomputable abbrev restTree (S : Finset D.Area) (i j : D.Area) := (S.erase i).erase j

structure Peel (S : Finset D.Area) (i j : D.Area) (t u : D.Gate) : Prop where
  left : i ∈ S
  right : j ∈ S
  big : i ∉ D.hubs
  hub : j ∈ D.hubs
  first : D.ties S i={t}
  here : D.joint j={t,u}
  colours : D.hue t.val ≠ D.hue u.val
  second : D.ties (S.erase i) j={u}

theorem peel_from (a : D.Alternates) (w : D.Subtree S) (m : i ∈ S) (g : i ∉ D.hubs)
    (e : D.ties S i={t}) : ∃ j u, D.Peel S i j t u := by
  have z : t ∈ D.ties S i := by simp [e]
  obtain ⟨p,j,h,n,q⟩ := D.in_ties.mp z
  have b := (a.opposite q p n).mpr g
  obtain ⟨u,y,k⟩ := a.pair b q
  have v : u ≠ t := fun d => y (d ▸ rfl)
  refine ⟨j,u,m,h,g,b,e,k,y,?_⟩
  have t₀ := a.neighbours q p n
  have skip (r) (f : r ∈ D.ties (S.erase i) j) : r ≠ t := by
    rintro rfl
    obtain ⟨_,x,l,w,s⟩ := D.in_ties.mp f
    have o := D.at_area.mpr (D.at_joint.mp s).1
    rw [t₀,mem_insert,mem_singleton] at o
    exact (mem_erase.mp l).1 (o.resolve_left w)
  apply Subset.antisymm
  · intro r f
    have l := (D.in_ties.mp f).1
    rw [k,mem_insert] at l
    exact l.resolve_left (skip _ f)
  have l : u ∈ D.ties S j := by rw [w.full j h b,k];simp
  obtain ⟨d,x,r,n',s⟩ := D.in_ties.mp l
  have f : x ≠ i := by
    intro c
    subst x
    exact v (mem_singleton.mp (e ▸ D.in_ties.mpr ⟨s,j,h,n,d⟩))
  exact singleton_subset_iff.mpr (D.in_ties.mpr ⟨d,x,mem_erase.mpr ⟨f,r⟩,n',s⟩)

namespace Peel
variable {D} (p : D.Peel S i j t u)
include p

theorem different : j ≠ i := fun e => p.big (e ▸ p.hub)
theorem apart : t ≠ u := fun d => p.colours (d ▸ rfl)
theorem at_i : t ∈ D.joint i := (D.in_ties.mp (p.first.symm ▸ mem_singleton_self t)).1
theorem at_j : t ∈ D.joint j := by simp [p.here]
theorem at_u : u ∈ D.joint j := by simp [p.here]
theorem middle : j ∈ S.erase i := mem_erase.mpr ⟨p.different,p.right⟩

theorem step : (D.restTree S i j).card+2=S.card := by
  have y := card_pos.mpr ⟨j,p.middle⟩
  rw [restTree,card_erase_of_mem p.middle,card_erase_of_mem p.left]
  rw [card_erase_of_mem p.left] at y
  omega

theorem switches :
    (D.restTree S i j ∩ D.hubs).card+1=(S ∩ D.hubs).card := by
  have g : D.restTree S i j ∩ D.hubs=(S ∩ D.hubs).erase j := by
    ext x
    simp only [restTree,mem_inter,mem_erase]
    exact ⟨fun ⟨⟨u,_,e⟩,t⟩ => ⟨u,e,t⟩,fun ⟨u,e,t⟩ => ⟨⟨u,fun b => p.big (b ▸ t),e⟩,t⟩⟩
  rw [g]
  exact card_erase_add_one (mem_inter.mpr ⟨p.right,p.hub⟩)

theorem subtree (a : D.Alternates) (w : D.Subtree S) : D.Subtree (D.restTree S i j) := by
  refine ⟨D.keep_linked (D.keep_linked w.linked p.first) p.second,?_,?_⟩
  · have := p.step
    have := p.switches
    have := w.size
    omega
  intro x h b
  obtain ⟨n,f⟩ := mem_erase.mp h
  obtain ⟨o,m⟩ := mem_erase.mp f
  refine Subset.antisymm (filter_subset ..) ?_
  intro v y
  obtain ⟨c,z,g,d,r⟩ := D.in_ties.mp (show v ∈ D.ties S x by rw [w.full _ m b];exact y)
  have s : z ≠ j := fun k => ((a.opposite c r d.symm).mp b) (k.symm ▸ p.hub)
  have l : z ≠ i := by
    rintro rfl
    have e : v=t := mem_singleton.mp (p.first ▸ D.in_ties.mpr ⟨r,x,m,o,c⟩)
    subst v
    have g := D.at_area.mpr (D.at_joint.mp y).1
    rw [a.neighbours p.at_j p.at_i p.different,mem_insert,mem_singleton] at g
    exact o (g.resolve_left n)
  exact D.in_ties.mpr ⟨c,z,mem_erase.mpr ⟨s,mem_erase.mpr ⟨l,g⟩⟩,d,r⟩

end Peel
end Hex.Honey.World
