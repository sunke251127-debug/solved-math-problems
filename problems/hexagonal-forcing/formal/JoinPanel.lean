import Hourglass
import TreeSides
import LocalSource
import Lower

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i : D.Area}

theorem two_ports (s : D.Separated) (c : Bool) (u : i ∈ D.hubs) :
    (D.ports c i).card=2 := by
  obtain ⟨p,g,⟨L⟩,rfl⟩ := D.arm u c
  exact L.exactly s

theorem through (s : D.Separated) (c : Bool) (u : i ∈ D.hubs) (y)
    (h : y ∈ D.middles i ∨ y ∈ D.ports (!c) i) :
    ∀ a ∈ D.ports c i, D.view c a y := by
  obtain ⟨p,g,⟨L⟩,rfl⟩ := D.arm u c
  exact L.throughout s h

theorem table_tip (s : D.Separated) (c : Bool) (i : D.Area) :
    ∃ v : D.Block, i ∈ D.hubs → v ∈ D.middles i ∧
      (∀ y ∈ D.middles i, D.view c y v) ∧ ∀ y ∈ D.ports (!c) i, D.view c v y := by
  by_cases u : i ∈ D.hubs
  · obtain ⟨p,g,⟨L⟩,rfl⟩ := D.arm u c
    exact ⟨_,fun _ => ⟨L.top_mid,fun _ m => L.below m,fun _ m => L.to_sink s m⟩⟩
  · exact ⟨D.anyBlock,fun h => (u h).elim⟩

noncomputable def panel [Nonempty D.Area] (s : D.Separated) (c : Bool) :
    Panel D.Area D.Block (D.view c) where
  refl := (D.law_view c).refl
  trans := (D.law_view c).trans
  tree := D.asTree.choose
  S := D.starts c
  T := D.starts (!c)
  dis := D.sep_view s c
  hubs := D.hubs
  src := D.ports c
  snk := D.ports (!c)
  mid := D.middles
  ssub := D.port_sub c
  tsub := D.port_sub (!c)
  link i := (D.asTree.choose_spec i).trans (D.ports_pair i c).symm
  cover := D.port_cover c
  localSource := fun _ _ u => D.local_source c u
  srcTwo := fun _ u => D.two_ports s c u
  snkTwo := fun _ u => D.two_ports s (!c) u
  hubSource := fun _ u => D.through s c u
  tip i := (D.table_tip s c i).choose
  tipSources := by
    intro j h a u
    have z := ((D.table_tip s c j).choose_spec h).1
    exact ⟨D.source_in z u, D.through s c h _ (.inl z) a⟩
  belowTip := fun j m => ((D.table_tip s c j).choose_spec m).2.1
  aboveTip := fun j m => ((D.table_tip s c j).choose_spec m).2.2
  soleSink := fun _ _ _ q n _ g => D.source_sole q n g

noncomputable def boards [Nonempty D.Area] (s : D.Separated)
    (h : 4 < Fintype.card D.Gate) : Boards D.Area D.Block D.le where
  A := D.panel s true
  B := D.panel s false
  dualS := rfl
  dualT := rfl
  eqF := rfl
  allS := fun _ m => D.incident_port m
  allT := fun _ m => D.incident_port m
  active := fun _ u => D.shared_port h u

noncomputable def certificate [Nonempty D.Area] (s : D.Separated)
    (h : 4 < Fintype.card D.Gate) : Certificate D.Area D.Block D.Gate D.le where
  W := D.boards s h
  cells := D.figures
  caps := D.costs
  ends := D.gate_card s true
  ports := fun j => D.ports_count s j true
  four := fun _ => D.atHub
  interfaces := D.total_ends
  endCount := D.all_links
  contacts := D.all_contacts
end Hex.Honey.World
