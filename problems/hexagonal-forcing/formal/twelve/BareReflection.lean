import PinnedPort
import MirrorMove
import ZeroArea

/-! Every reflection fixing a region also preserves its neutral core. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem reflect_core (h : (D.sector i).Compact) (v : p.areaMap i=i) :
    D.bare i=(D.bare i).image p.g.chart.f := by
  have w := p.area i
  rw [v] at w
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (le_of_eq (card_image_of_injective _ p.g.chart.inj).symm)
  intro y yp
  obtain ⟨x,m,rfl⟩ := mem_image.mp yp
  have b := (D.sector i).csub m
  have c : p.g.chart.f x ∈ i.val := w.symm ▸ mem_image_of_mem _ b
  apply ((D.sector i).short_core h c).mpr
  rw [card_eq_zero]
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨t,z⟩
  obtain ⟨_,q,r,d⟩ := in_contact.mp ((D.sector i).tag_eq.mpr ⟨c,z⟩)
  have q' : p.g.chart.f q ∈ D.room (p.gateMap t).val := by
    rw [p.room]
    exact mem_image_of_mem _ r
  have adj := p.g.chart.adj d
  rw [p.invol] at adj
  have u : x ∈ contact i.val (D.room (p.gateMap t).val) :=
    in_contact.mpr ⟨b,_,q',adj⟩
  have e := ((D.sector i).short_core h b).mp m
  exact (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp e))
    ⟨p.gateMap t,((D.sector i).tag_eq.mp u).2⟩

theorem core_mirror (h : (D.sector i).Compact) (v : p.areaMap i=i)
    (b : p.g.mirror=true) : ParityMotion true (D.bare i) (D.bare i) := by
  have e := p.reflect_core h v
  rw [funext p.g.action] at e
  exact ⟨_,b,e⟩

theorem clip_mirror (v : p.areaMap i=i) (b : p.g.mirror=true) :
    ParityMotion true (D.clip i) (D.clip i) := by
  have e := place_clip_eq p.keep (p.area i)
  rw [v,funext p.g.action] at e
  exact ⟨_,b,e⟩

end Wheel

end Hex.Honey.World
