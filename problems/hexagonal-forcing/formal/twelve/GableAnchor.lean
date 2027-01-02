import NonaBoard
import ShoreBuild

/-! A six-cell pivot may carry any certified open cost. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d k : ℕ} {L Z X : List Pt} {T : QuotientData h n m d}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j : Fin m}

namespace QuotientData

theorem CenterTable.center_pivot (z : T.CenterTable L R hop)
    (p : ∀ u ∈ Z, u ∈ L)
    (w : ∀ u ∈ L, ∀ d : I, Hits Z (corner u d) ↔ T.block (corner u d)=i)
    (o : simple R i false) (U W : List (Row m))
    (r : Floor R (fullMask m) (fullMask m) k U=true)
    (f : Floor R (absent i) (absent i) k W=true) : SupportedPivot L.toFinset Z.toFinset true k := by
  have e := T.toLayout.exact_cells z.layout
  have a : Z.toFinset ⊆ L.toFinset := fun _ r => List.mem_toFinset.mpr (p _ (List.mem_toFinset.mp r))
  have l : ∀ v ∈ verts Z.toFinset, Live T.inside v := by
    intro v h
    rw [e,← live_repr]
    exact verts_mono a h
  have mark (v) (h : Live T.inside v) : v ∈ verts Z.toFinset ↔ T.block v=i := by
    rw [e,← live_repr] at h
    obtain ⟨u,y,x⟩ := mem_verts.mp h
    obtain ⟨d,rfl⟩ := mem_corners.mp x
    rw [← hits_iff]
    exact w _ (List.mem_toFinset.mp y) d
  have entry (v) (y : v ∈ verts Z.toFinset) : Live T.inside v ∧ T.block v=i :=
    ⟨l _ y,(mark v (l v y)).mp y⟩
  obtain ⟨un,cost⟩ := T.score_open z.good z.law z.paths entry o r f
  refine ⟨z.flat,a,T.patch,e,T.toMesh.physical z.good.valid,l,un,?_,cost⟩
  intro f₀ h g h' r'
  obtain ⟨r,v,t⟩ := T.read z.good f₀ h
  have u := Frontier.relax z.law o ((T.links.same_states R hop z.paths r).mp v)
  apply (T.write z.good ((T.links.same_states R hop z.paths _).mpr u)).eqOn
    (T.toMesh.physical z.good.valid)
  intro x q
  change g x=if T.block x=i then true else r (T.block x)
  by_cases y : x ∈ verts Z.toFinset
  · rw [if_pos ((mark x q).mp y),r' x y]
  rw [if_neg (mt (mark x q).mpr y),h' x q y,t x q]

end QuotientData
end Hex.Honey
