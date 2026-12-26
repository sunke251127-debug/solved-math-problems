import Branches

/-! The two possible exits of a short contact both have a predecessor
at the same corner of the contact cell, outside the terminal. -/
namespace Hex.Honey
set_option maxHeartbeats 7000000 in
theorem across_contact (m : Mask) (c : Bool) (r : runs m c) (a : six m=2) :
    ∃ u, flag m u=false ∧ tint u=c ∧
      ∀ v, flag m v=false → tint v=(!c) → v=u-1 ∨ v=u+1 := by
  revert c r a
  refine cases6 (P:=fun s => ∀ c, runs s c → six s=2 →
    ∃ u, flag s u=false ∧ tint u=c ∧
      ∀ v, flag s v=false → tint v=(!c) → v=u-1 ∨ v=u+1) ?_ m
  decide +kernel

end Hex.Honey
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

theorem last_step (n : x ∉ D.starts c) :
    ∃ e ∈ D.E, D.origin (!c) e=x ∧ D.origin c e ≠ x := by
  by_contra! h
  apply n
  exact mem_minima.mpr fun y r => D.descend c (fun b => b=x)
    (fun e m z => h _ m z) r rfl

theorem crossing_cell {e : Seg} (m : e ∈ D.E) (n : D.origin c e ≠ D.origin (!c) e)
    (a : D.Alone i (D.origin (!c) e)) : ∃ p ∈ i.val, e ∈ sides p := by
  obtain ⟨p,t,g⟩ := mem_edges.mp m
  have h : p ∈ D.rest := by
    refine mem_sdiff.mpr ⟨t,?_⟩
    intro h
    obtain ⟨u,k⟩ := D.terminals.at_all.mp h
    have same (s : Bool) : D.origin s e=u.val :=
      (D.labelled.mp ((D.inRoom.mp k).2 (hit_cell g (end_hit s e)))).2
    exact n ((same c).trans (same _).symm)
  obtain ⟨j,v⟩ := zone_here h
  have w := a j (D.atVertex (mem_verts.mpr ⟨p,v,hit_cell g (end_hit ..)⟩))
  exact ⟨p,w ▸ v,g⟩

theorem two_hues (a : D.Separated) (i : D.Area) : 2 ≤ (D.figures i).q := by
  obtain ⟨p,m,u⟩ := D.port_each true i
  obtain ⟨q,n,v⟩ := D.port_each false i
  exact one_lt_card.mpr ⟨p,m,q,n,fun e => D.not_both a u (e.symm ▸ v)⟩

theorem contact_ancestor (a : D.Separated)
    (small : (D.figures i).q+4*(D.figures i).D ≤ 12) (m : b ∈ D.ports c i) :
    ∃ y, y ≠ b ∧ ∀ e ∈ D.E, D.origin c e=b → D.origin (!c) e ≠ b →
      D.Alone i (D.origin (!c) e) → D.view c y (D.origin (!c) e) := by
  let Q := D.sector i
  obtain ⟨r,s⟩ := D.atPort.mp m
  let t : D.Gate := ⟨b,D.inTops.mpr (D.in_gate s)⟩
  have h : t ∈ Q.near := (D.near i t).mp r
  obtain ⟨p,k,w⟩ := Q.chosen h
  have eq : Q.hue t=c := (D.side_eq a (D.gate t)).mp s
  have ok := (Q.regular t).pattern p k
  rw [eq] at ok
  have d := Q.sides_exact small (D.two_hues a i) k w
  rw [degree_six] at d
  obtain ⟨u,z,l,g⟩ := across_contact _ _ ok d
  have f (v) : D.lab (corner p v)=b ↔ flag (ringBits (Q.T.set t) p) v=true :=
    D.at_flag (w:=i) k t v
  refine ⟨D.lab (corner p u),fun y => Bool.false_ne_true (z.symm.trans ((f _).mp y)),?_⟩
  intro e me lo up alone
  have n : D.origin c e ≠ D.origin (!c) e := by rw [lo];exact up.symm
  obtain ⟨q,rq,side⟩ := D.crossing_cell me n alone
  obtain ⟨j,eqj⟩ := mem_corners.mp (hit_cell side (end_hit c e))
  have hq : t ∈ Q.tags q :=
    D.tag_of_corner (w:=i) rq j t ((congrArg D.lab eqj).trans lo)
  have pr : q=p := card_le_one.mp (Q.all_short small t) _
    (Q.tag_eq.mpr ⟨rq,hq⟩) _ (Q.tag_eq.mpr ⟨k,w⟩)
  subst q
  obtain ⟨v,ev⟩ := mem_corners.mp (hit_cell side (end_hit (!c) e))
  have ve : D.lab (corner p v)=D.origin (!c) e := congrArg D.lab ev
  have y : tint v=(!c) := by
    rw [← corner_tint p,ev]
    cases c <;> rfl
  have x : flag (ringBits (Q.T.set t) p) v=false :=
    Bool.eq_false_iff.mpr (fun a => up (ve.symm.trans ((f v).mpr a)))
  have live := D.area_sub i k
  rw [← ve]
  rcases g v x y with rfl|rfl
  · exact D.prev_arc live l
  · exact D.next_arc live l

end Hex.Honey.World
