import ThirdCycle
import DuoImage

/-! Transport the area and terminal permutations around a threefold
rotation. Neither permutation needs a rotation-invariant perfect matching. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

structure ThirdTurn where
  g : Pose
  turn : Triangular g
  keep : D.A=D.A.image g.chart.f

namespace ThirdTurn
variable {D} (p : D.ThirdTurn)

noncomputable def gateMap : D.Gate → D.Gate := placedGate (D:=D) (E:=D) p.keep
noncomputable def areaMap (i : D.Area) : D.Area :=
  (place_area (D:=D) (E:=D) p.keep i).choose

theorem area (i : D.Area) : (p.areaMap i).val=i.val.image p.g.chart.f :=
  (place_area (D:=D) (E:=D) p.keep i).choose_spec

theorem port (b : t ∈ D.split.neighbors i) :
    p.gateMap t ∈ D.split.neighbors (p.areaMap i) :=
  place_port p.keep (p.area i) b

theorem room (t : D.Gate) :
    D.room (p.gateMap t).val=(D.room t.val).image p.g.chart.f := place_room p.keep _

theorem clip_size (i : D.Area) : (D.clip (p.areaMap i)).card=(D.clip i).card := by
  rw [place_clip_eq p.keep (p.area i),card_image_of_injective _ p.g.chart.inj]

theorem triple_image (A : Finset Pt) :
    ((A.image p.g.chart.f).image p.g.chart.f).image p.g.chart.f=A := by
  rw [image_image,image_image,funext p.g.action]
  have w : (p.g.map ∘ p.g.map) ∘ p.g.map=id := funext p.turn.cycles
  rw [w,image_id]

theorem area_action : ThirdAction p.areaMap := by
  intro i
  have e : (p.areaMap (p.areaMap (p.areaMap i))).val=i.val := by
    rw [area,area,area,triple_image]
  obtain ⟨x,m⟩ := (regions D.rest).non i
  have w : x ∈ (p.areaMap (p.areaMap (p.areaMap i))).val := by rw [e];exact m
  exact (regions D.rest).unique_cell w m

theorem gate_action : ThirdAction p.gateMap := by
  intro t
  have e : D.room (p.gateMap (p.gateMap (p.gateMap t))).val=D.room t.val := by
    rw [room,room,room,triple_image]
  obtain ⟨x,m⟩ := D.end_non (D.gate t)
  have z : Honey.corner x 0 ∈ corners x := mem_image_of_mem _ (mem_univ _)
  exact Subtype.ext ((D.room_label (t:=p.gateMap (p.gateMap (p.gateMap t))) (e.symm ▸ m) z).symm.trans
    (D.room_label m z))

theorem port_size (i : D.Area) : (D.figures (p.areaMap i)).q=(D.figures i).q := by
  have h (j) : (D.figures j).q ≤ (D.figures (p.areaMap j)).q :=
    card_le_card_of_injOn p.gateMap (fun _ m => p.port m) p.gate_action.inj.injOn
  have q := h (p.areaMap (p.areaMap i))
  rw [p.area_action i] at q
  exact le_antisymm ((h (p.areaMap i)).trans q) (h i)

theorem no_edge (hk : 3≤k) (a : Optimal D.A k) (m : t ∈ D.split.neighbors i)
    (b : p.areaMap i=i) (e : p.gateMap t=t) : False := by
  have area := p.area i
  have room := p.room t
  rw [b] at area
  rw [e] at room
  apply p.turn.no_pair ((D.sector i).sight_pair (D.optimal_compact hk a i) m).2
  intro x l
  rw [← p.g.action]
  obtain ⟨d,y,n,v⟩ := in_contact.mp l
  refine in_contact.mpr ⟨?_,p.g.chart.f y,?_,p.g.chart.adj v⟩
  · change p.g.chart.f x ∈ D.room t.val
    exact room.symm ▸ mem_image_of_mem _ d
  change p.g.chart.f y ∈ i.val
  exact area.symm ▸ mem_image_of_mem _ n

end ThirdTurn

end Hex.Honey.World
