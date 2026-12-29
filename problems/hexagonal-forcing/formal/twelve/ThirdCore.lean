import ThirdOrder

/-! The fixed area contains a fixed core hexagon. The argument
works for arbitrary optimal orders and for any choice of matching. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem core_move {c : Bool} {F : Chart c} (hk : 3≤k) (a : Optimal D.A k)
    (e : D.A=D.A.image F.f) (b : i.val=i.val.image F.f)
    {x : Pt} (m : x ∈ (D.sector i).core) : F.f x ∈ (D.sector i).core := by
  let Q := D.sector i
  have h : Q.Compact := D.optimal_compact hk a i
  have s : F.f x ∈ i.val := by
    rw [b]
    exact mem_image_of_mem _ (show x ∈ i.val from Q.csub m)
  apply (Q.short_core h s).mpr
  rw [card_eq_zero]
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨t,z⟩
  obtain ⟨y,l,r⟩ := degree_pos.mp (Q.tag.mp z)
  let u := placedGate (D:=D) (E:=D) (place_inverse (D:=D) (E:=D) e) t
  have w : D.room u.val=(D.room t.val).image F.inverse.f :=
    place_room (place_inverse (D:=D) (E:=D) e) t.val
  have y' : F.inverse.f y ∈ D.room u.val := by
    rw [w]
    exact mem_image_of_mem _ l
  have v := F.inverse.adj r
  rw [F.undo] at v
  exact Q.core_far (i:=u) h m y' v

namespace ThirdTurn
variable {D} (p : D.ThirdTurn)

theorem central_area (p : D.ThirdTurn) (hk : 3≤k) (a : Optimal D.A k) :
    ∃ i, p.areaMap i=i := by
  by_contra! h
  have u := p.area_action.card_three (X:=univ) (fun _ _ => mem_univ _) (fun i _ => h i)
  rw [card_univ,D.area_count_flat hk a (p.no_defect hk a)] at u
  have := (p.divisibility hk a).2
  omega

theorem center_size (hk : 3≤k) (a : Optimal D.A k) (b : p.areaMap i=i) :
    ((D.figures i).q=6 ∧ (D.sector i).core.card=4) ∨
    ((D.figures i).q=12 ∧ (D.sector i).core.card=13) := by
  have q := p.fixed_ports hk a b
  have l := D.region_list hk a.2.2.1 a.2.2.2 i
  have z : (D.sector i).core.card=(D.figures i).z :=
    (D.sector i).bare_card (D.optimal_compact hk a i)
  unfold Region.listed at l
  omega

theorem fixed_cell (hk : 3≤k) (a : Optimal D.A k) (b : p.areaMap i=i) :
    ∃ x ∈ (D.sector i).core, p.g.map x=x := by
  have v := p.area i
  rw [b] at v
  by_contra! bad
  have m := p.turn.cycles.card_three (X:=(D.sector i).core) (fun x h => by
    rw [← p.g.action]
    exact D.core_move hk a p.keep v h) bad
  have := p.center_size hk a b
  omega

theorem unique_center (hk : 3≤k) (a : Optimal D.A k) (b : p.areaMap i=i)
    (d : p.areaMap j=j) : i=j := by
  obtain ⟨x,m,u⟩ := p.fixed_cell hk a b
  obtain ⟨y,n,v⟩ := p.fixed_cell hk a d
  have := p.turn.unique u v
  subst y
  exact (regions D.rest).unique_cell (x:=i) (y:=j)
    ((D.sector i).csub m) ((D.sector j).csub n)

end ThirdTurn

end Hex.Honey.World
