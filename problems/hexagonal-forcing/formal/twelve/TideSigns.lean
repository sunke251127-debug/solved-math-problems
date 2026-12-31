import TidePrice
import TideGround

/-! Odd stamps mark zero weights. At a six-cell terminal with no such contact the unique neighbouring five-cell hub carries weight minus one. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

variable {i j : D.Area} {t u : D.Gate}

def quiet (A X : Finset Pt) :=
  ∀ p ∈ spots A X, stamp (basin A X p).card%2≠1

theorem Inc.odd (hk : 3≤k) (a : Optimal D.A k) (b : Inc D i t p U) :
    stamp U.card%2=1 ↔ D.valence i t=0 := by
  have h := b.member
  obtain ⟨_,_,R,S,c,rfl⟩ := b
  exact D.stamp_zero hk a h c

theorem quiet_iff (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    quiet D.A (D.room t.val) ↔ ∀ j ∈ D.adjacentAreas t, D.valence j t≠0 := by
  constructor
  · intro e j h
    obtain ⟨p,m,b⟩ := pin_from hk a h
    exact fun y => e p m ((b.odd hk a).mpr y)
  intro e p m y
  obtain ⟨j,b⟩ := spots_at hk a m
  exact e j b.member ((b.odd hk a).mp y)

theorem hub_area (hk : 3≤k) (a : Optimal D.A k) :
    i ∈ D.hubs ↔ i.val.card=5 := by
  obtain ⟨m,q,d⟩ := Books.labels D hk a i
  rw [D.atHub,← q,← d]
  simp only [Books.sizes,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with m|m|m|m|m|m|m|m|m <;> rw [m] <;> decide

theorem quiet_loss (hk : 3≤k) (a : Optimal D.A k)
    (z : quiet D.A (D.room t.val)) (y : D.numRegion t=3) :
    ∃ j ∈ D.adjacentAreas t, D.valence j t<0 := by
  by_contra! w
  have g := (quiet_iff hk a t).mp z
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨_,u,v⟩ := D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  have s : (∑ _j ∈ D.adjacentAreas t, (1:ℤ))≤∑ j ∈ D.adjacentAreas t, D.valence j t :=
    sum_le_sum fun j h => by have := w j h; have := g j h; omega
  rw [sum_const,nsmul_eq_mul,mul_one,D.area_card,y,
      D.valence_total (D.separated (by omega) l) u v] at s
  omega

theorem loss_location (hk : 3≤k) (a : Optimal D.A k) (m : i ∈ D.adjacentAreas t) :
    D.valence i t<0 ↔
      (D.room t.val).card=6 ∧ quiet D.A (D.room t.val) ∧ i.val.card=5 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have s := (D.six_cells hk a.2.2.1 a.2.2.2 t).2.1
  constructor
  · intro f
    obtain ⟨_,v,w⟩ := (D.edge_weight hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 m).2.2.2 f
    obtain ⟨r,b,_⟩ := D.ternary_root hk a ((D.at_fork 3).mpr v)
    exact ⟨by omega,(quiet_iff hk a t).mpr (fun j h => by
      by_cases e : j=i
      · subst j; omega
      rw [w _ h e]; decide),(hub_area hk a).mp
        (D.loss_hub trine_tables hk a b (D.loss_iff.mpr ⟨m,f⟩)).2.2.2.1⟩
  rintro ⟨e,n,u⟩
  obtain ⟨j,h,b⟩ := quiet_loss hk a n (by omega)
  obtain ⟨r,p,_⟩ := D.ternary_root hk a ((D.at_fork (t:=t) 3).mpr (by omega))
  have g := (D.loss_branch trine_tables hk a p (D.loss_iff.mpr ⟨h,b⟩)).2.1
  have d : i ∈ D.forkHubs t := mem_inter.mpr ⟨m,(hub_area hk a).mpr u⟩
  rw [g,mem_singleton] at d
  exact d.symm ▸ b

end Shores

end Hex.Honey
