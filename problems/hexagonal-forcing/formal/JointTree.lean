import TreePeel
import IntegerCone

/-! Local characterization of the equality case. No embedding into
a prescribed chain, axis or preferred placement is assumed. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}

def DistinctHues (i : D.Area) :=
  ∀ t ∈ D.joint i, ∀ u ∈ D.joint i, D.hue t.val=D.hue u.val → t=u

def MinimalNode (i : D.Area) := (D.rows i).card=64 ∧ D.DistinctHues i

def MinimalOn (S : Finset D.Area) := ∀ i ∈ S, i ∉ D.hubs → D.MinimalNode i

theorem thin_card (p : D.DistinctHues i) (q : t ∈ D.joint i) :
    ((D.joint i).erase t).card ≤ 1 := by
  apply card_le_one.mpr
  intro u a v b
  obtain ⟨d,c⟩ := mem_erase.mp a
  obtain ⟨n,m⟩ := mem_erase.mp b
  have y := mt (p u c t q) d
  have z := mt (p v m t q) n
  exact p u c v m ((show ∀ a b c : Bool, a ≠ c → b ≠ c → a=b by decide) _ _ _ y z)

theorem through_local (a : D.SmallRows i ∨ D.LargeRows i) (q : t ∈ D.joint i) :
    D.StraightThrough i t ((D.joint i).erase t) ↔ D.MinimalNode i := by
  constructor
  · rintro ⟨s,k,h⟩
    refine ⟨s.1,fun u x v y e => ?_⟩
    by_cases z : u=t
    · subst u
      exact by_contra fun w => h v (mem_erase.mpr ⟨Ne.symm w,y⟩) e
    by_cases g : v=t
    · subst v
      exact (h u (mem_erase.mpr ⟨z,x⟩) e.symm).elim
    exact card_le_one.mp k _ (mem_erase.mpr ⟨z,x⟩) _ (mem_erase.mpr ⟨g,y⟩)
  rintro ⟨s,p⟩
  refine ⟨?_,D.thin_card p q,?_⟩
  · exact a.resolve_right (fun ⟨_,_,y,_⟩ => by omega)
  intro u m e
  exact (mem_erase.mp m).1 (p u (mem_erase.mp m).2 t q e.symm)

theorem through_iff (a : D.Regular) (b : i ∉ D.hubs) (q : t ∈ D.joint i) :
    D.StraightThrough i t ((D.joint i).erase t) ↔ D.MinimalNode i :=
  D.through_local (a.big _ b) q

theorem minimal_step (p : D.Peel S i j t u) :
    D.MinimalOn S ↔ D.MinimalNode i ∧ D.MinimalOn (D.restTree S i j) := by
  refine ⟨fun h => ⟨h i p.left p.big,fun _ m => h _ (mem_erase.mp (mem_erase.mp m).2).2⟩,?_⟩
  rintro ⟨m,v⟩ x y n
  by_cases k : x=i
  · exact k.symm ▸ m
  have d : x ≠ j := fun e => n (e.symm ▸ p.hub)
  exact v x (mem_erase.mpr ⟨d,mem_erase.mpr ⟨k,y⟩⟩) n

theorem minimal_degree (a : D.Alternates) (p : D.MinimalOn univ) (i : D.Area) :
    D.DistinctHues i ∧ (D.joint i).card ≤ 2 := by
  by_cases b : i ∈ D.hubs
  · exact ⟨fun _ m => (a.hub_slot b m).2,(a.hub_card b).le⟩
  have h := (p i (mem_univ _) b).2
  refine ⟨h,?_⟩
  by_cases m : (D.joint i).Nonempty
  · obtain ⟨t,g⟩ := m
    have y := D.thin_card h g
    rw [card_erase_of_mem g] at y
    omega
  rw [not_nonempty_iff_eq_empty.mp m]
  simp

end Hex.Honey.World
