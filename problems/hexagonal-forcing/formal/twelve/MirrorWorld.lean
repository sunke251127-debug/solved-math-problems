import ThirdCore

/-! Reflection of the terminal tree. Interchanging the vertex colours excludes fixed terminals. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

structure Mirror where
  g : Pose
  reverse : g.mirror=true
  colour : (!tint g.turn)=true
  invol : Function.Involutive g.chart.f
  keep : D.A=D.A.image g.chart.f

namespace Mirror
variable {D} (p : D.Mirror)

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

theorem area_action : Function.Involutive p.areaMap := by
  intro i
  have e : (p.areaMap (p.areaMap i)).val=i.val := by
    rw [area,area,image_image,show p.g.chart.f ∘ p.g.chart.f=id from funext p.invol,image_id]
  obtain ⟨x,m⟩ := (regions D.rest).non i
  exact (regions D.rest).unique_cell (show x ∈ (p.areaMap (p.areaMap i)).val by rw [e];exact m) m

theorem gate_action : Function.Involutive p.gateMap := by
  intro t
  have e : D.room (p.gateMap (p.gateMap t)).val=D.room t.val := by
    rw [room,room,image_image,show p.g.chart.f ∘ p.g.chart.f=id from funext p.invol,image_id]
  obtain ⟨x,m⟩ := D.end_non (D.gate t)
  have z : Honey.corner x 0 ∈ corners x := mem_image_of_mem _ (mem_univ _)
  exact Subtype.ext ((D.room_label (t:=p.gateMap (p.gateMap t)) (e.symm ▸ m) z).symm.trans
    (D.room_label m z))

theorem port_size (i : D.Area) : (D.figures (p.areaMap i)).q=(D.figures i).q := by
  have h (j) : (D.figures j).q ≤ (D.figures (p.areaMap j)).q :=
    card_le_card_of_injOn p.gateMap (fun _ m => p.port m) p.gate_action.injective.injOn
  have q := h (p.areaMap i)
  rw [p.area_action i] at q
  exact le_antisymm q (h i)

theorem free_terminals (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    p.gateMap t≠t := by
  intro fix
  have f : placement (D:=D) (E:=D) p.keep t.val=t.val := congrArg Subtype.val fix
  have z {x y : D.Block} (r : D.le x y) :
      D.le (placement (D:=D) (E:=D) p.keep y) (placement (D:=D) (E:=D) p.keep x) :=
    by
      have v := place_order (D:=D) (E:=D) p.keep r
      rwa [if_pos p.colour] at v
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have s := D.separated (show 2≤k by omega) l
  rcases D.gate t with b|b
  · refine D.not_both (c:=true) (b:=t.val) s (mem_minima.mpr b) (mem_minima.mpr ?_)
    intro j m
    have h := z (x:=t.val) (y:=j) m
    rw [f] at h
    exact (placement (D:=D) (E:=D) p.keep).injective ((b _ h).trans f.symm)
  refine D.not_both (c:=false) (b:=t.val) s (mem_minima.mpr b) (mem_minima.mpr ?_)
  intro j m
  have h := z (x:=j) (y:=t.val) m
  rw [f] at h
  exact (placement (D:=D) (E:=D) p.keep).injective ((b _ h).trans f.symm)

end Mirror

end Hex.Honey.World
