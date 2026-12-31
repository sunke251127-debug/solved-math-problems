import StripAxis
import StripHome0
import StripHome1
import StripHome2
import StripHome3
import StripHome4
import StripHome5

/-! Among the six truncations at a four-port region the only placement meeting column 2 is the entire two-seed centre. Every ternary stamp then needs a missing cell inside the strip. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Grow
variable {i : D.Area} {t : D.Gate}
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem homes : OnStock (OnlyHome BoxBase2.cells) grid4 :=
  OnStock.cons home0 (OnStock.cons home1 (OnStock.cons home2 (OnStock.cons home3
    (OnStock.cons home4 (OnStock.cons home5 (OnStock.nil _))))))

def stripGaps : List Pt := [(1,-2),(1,-3),(1,6),(1,7),(3,-3),(3,-4),(3,5),(3,6)]

theorem strip_four (hk : 3≤k) (a : Optimal D.A k) (d : 0<(D.figures i).D)
    (q : (D.figures i).q=4) (u : Band D.A BoxBase2.cells) (v : ∃ p ∈ i.val, p.1=2)
    (b : t ∈ D.forks 3) : False := by
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  obtain ⟨L,l,m⟩ := D.matched_loose hk a q (by omega) (by decide) loose2 gridRun4
  obtain ⟨p,f,w⟩ := v
  have e := strip_unique (homes _ l) u (inside_clip i) m (mem_union_left _ f) w
  let g : Pose := ⟨0,0,false⟩
  have r : g.chart.f=id := by
    rw [funext g.action]
    funext p
    exact zero_add _
  have h : D.clip i=BoxBase2.cells.toFinset.image g.chart.f := by rw [r,image_id,e]
  have j : inspect3 BoxBase2.cells stripGaps=true := by decide +kernel
  obtain ⟨x,y,k⟩ := D.trace_shadow trine_tables.rooms hk a d b h j
  rw [r,id_eq] at k
  have b : 0≤x.1 ∧ x.1≤4 ∧ x ∉ BoxBase2.cells :=
    (by decide +kernel : ∀ x ∈ stripGaps, 0≤x.1 ∧ x.1≤4 ∧ x ∉ BoxBase2.cells) _ y
  exact b.2.2 (u _ (inside_shadow k) b.1 b.2.1)

end Ternary

end Hex.Honey
