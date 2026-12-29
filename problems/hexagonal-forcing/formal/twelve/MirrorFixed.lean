import MirrorWorld
import TreeFixed
import MirrorTint

/-! All fixed cells lie in the same area. This applies to every mirror of the patch. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Mirror
variable {D} (q : D.Mirror)

theorem unique_area (hk : 3≤k) (a : Optimal D.A k) (b : q.areaMap i=i)
    (r : q.areaMap j=j) : j=i := by
  let f : D.Area ⊕ D.Gate → D.Area ⊕ D.Gate := Sum.map q.areaMap q.gateMap
  let g : D.Area × D.Gate → D.Area × D.Gate := Prod.map q.areaMap q.gateMap
  have z : D.split.incidences.card+1=(univ : Finset (D.Area ⊕ D.Gate)).card := by
    rw [card_univ,Fintype.card_sum]
    exact D.split.fixed_values.1
  suffices eq : (Sum.inl j : D.Area ⊕ D.Gate)=Sum.inl i from Sum.inl.inj eq
  refine Net.tree_fixed_unique (f:=f) (g:=g) D.split.connected.conn z
    (mem_univ (Sum.inl i : D.Area ⊕ D.Gate)) (mem_univ (Sum.inl j : D.Area ⊕ D.Gate)) ?_ ?_ ?_ ?_ (fun _ => mem_univ _)
  · exact congrArg Sum.inl b
  · exact congrArg Sum.inl r
  · rintro ⟨h,t⟩ m
    have p : t ∈ D.split.neighbors h :=
      (D.split.at_i h t).mpr ((D.split.inc (h,t)).mp m)
    constructor
    · change (q.areaMap h,q.gateMap t) ∈ D.split.incidences
      rw [D.split.inc]
      exact (D.split.at_i (q.areaMap h) (q.gateMap t)).mp (q.port p)
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,t⟩ _ w
    change (q.areaMap h,q.gateMap t)=(h,t) at w
    exact q.free_terminals hk a t (congrArg Prod.snd w)

theorem area_of_cell {x : Pt} (m : x ∈ i.val) (f : q.g.map x=x) :
    q.areaMap i=i := by
  apply (regions D.rest).unique_cell _ m
  change x ∈ (q.areaMap i).val
  rw [q.area]
  exact mem_image.mpr ⟨x,m,(q.g.action _).trans f⟩

theorem no_fixed_room (hk : 3≤k) (a : Optimal D.A k) {x : Pt}
    (m : x ∈ D.room t.val) (f : q.g.map x=x) : False := by
  have l : x ∈ D.room (q.gateMap t).val := by
    rw [q.room]
    exact mem_image.mpr ⟨x,m,(q.g.action _).trans f⟩
  have z : Honey.corner x 0 ∈ corners x := mem_image_of_mem _ (mem_univ _)
  exact q.free_terminals hk a t (Subtype.ext ((D.room_label l z).symm.trans (D.room_label m z)))

end Mirror

namespace ThirdTurn
variable {D} (p : D.ThirdTurn)

theorem reflection (hk : 3≤k) (a : Optimal D.A k) (b : p.areaMap i=i)
    {g : Pose} (m : g.mirror=true) (e : D.A=D.A.image g.map) :
    ∃ q : D.Mirror, q.g=g ∧ q.areaMap i=i := by
  obtain ⟨x,o,u⟩ := p.fixed_cell hk a b
  let Q := D.sector i
  have pos : 0<D.A.card :=
    card_pos.mpr ⟨x, D.area_sub i (Q.csub o)⟩
  have t : g.map x=x :=
    bary_fixed pos (p.turn.bary_zero (by rw [← funext p.g.action];exact p.keep) u) e
  have s : D.A=D.A.image g.chart.f := by rw [funext g.action];exact e
  obtain ⟨j,y⟩ := place_area (D:=D) (E:=D) s i
  have z : x ∈ i.val := Q.csub o
  have jx : x ∈ j.val := by
    rw [y]
    exact mem_image.mpr ⟨_,z,(g.action _).trans t⟩
  have eq : j=i := (regions D.rest).unique_cell jx z
  subst j
  have r : 1<Q.core.card := by
    change 1<(D.sector i).core.card
    have := p.center_size hk a b
    omega
  have w := p.area i
  rw [b] at w
  have c : (!tint g.turn)=true :=
    mirror_axis_colour p.turn m u t o (Q.core_flat ⟨_,o⟩).linked r
      (fun v h => by rw [← p.g.action]; exact D.core_move hk a p.keep w h)
      (fun v h => by rw [← g.action]; exact D.core_move hk a s y h)
      (Q.saturated (D.optimal_compact hk a i) (p.no_defect hk a i)).tree
  let q : D.Mirror := ⟨g,m,c,Pose.involutive_chart m t,s⟩
  exact ⟨q,rfl,q.area_of_cell z t⟩

end ThirdTurn

end Hex.Honey.World
