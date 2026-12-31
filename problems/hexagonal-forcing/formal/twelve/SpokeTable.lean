import DuoWitness
import WideSocket

/-! Read the full four-cell terminal on a canonical arm from its quotient. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d : ℕ} {L S X Y : List Pt} {T : QuotientData h n m d}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j : Fin m} {p q : Pt}

theorem CenterTable.socket_end (z : T.CenterTable L R hop)
    (a : X.toFinset.card=4) (b : ∀ u ∈ X, u ∈ L)
    (w : ∀ u ∈ L, ∀ d : I, Hits X (corner u d) ↔ T.block (corner u d)=i)
    (s : simple R i false) :
    SideEnd T.patch X.toFinset true := by
  have e := T.toLayout.exact_cells z.layout
  have l : ∀ v ∈ verts X.toFinset, Live T.inside v := by
    intro v t
    rw [e,← live_repr]
    apply verts_mono _ t
    exact fun _ r => List.mem_toFinset.mpr (b _ (List.mem_toFinset.mp r))
  have mark (v) (h : Live T.inside v) : v ∈ verts X.toFinset ↔ T.block v=i := by
    rw [e,← live_repr] at h
    obtain ⟨u,y,x⟩ := mem_verts.mp h
    obtain ⟨d,rfl⟩ := mem_corners.mp x
    rw [← hits_iff]
    exact w _ (List.mem_toFinset.mp y) d
  refine ⟨a,?_,?_,?_⟩
  · intro p r
    change T.inside p
    rw [e]
    exact List.mem_toFinset.mpr (b _ (List.mem_toFinset.mp r))
  · intro f h v p u q
    obtain ⟨g,_,r⟩ := T.read z.good f h
    rw [r v (l v p),r u (l u q),(mark v (l v p)).mp p,(mark u (l u q)).mp q]
  intro f o g t u
  obtain ⟨r,v,k⟩ := T.read z.good f o
  have x := Frontier.relax z.law s ((T.links.same_states R hop z.paths r).mp v)
  apply (T.write z.good ((T.links.same_states R hop z.paths _).mpr x)).eqOn
    (T.toMesh.physical z.good.valid)
  intro y q
  change g y=if T.block y=i then true else r (T.block y)
  by_cases j : y ∈ verts X.toFinset
  · rw [if_pos ((mark y q).mp j),u y j]
  rw [if_neg (mt (mark y q).mpr j),t y q j,k y q]

theorem CenterTable.sleeve (z : T.CenterTable L R hop)
    (e : L.toFinset=basePair.toFinset ∪ S.toFinset)
    (p : ∀ u ∈ basePair, u ∈ X)
    (v : SideEnd T.patch X.toFinset true) :
    WitnessSocket basePair.toFinset S.toFinset true := by
  have g := T.toLayout.exact_cells z.layout
  rw [e] at g
  exact ⟨T.patch,g,T.toMesh.physical z.good.valid,X.toFinset,
    fun _ m => List.mem_toFinset.mpr (p _ (List.mem_toFinset.mp m)),v⟩

end Hex.Honey.QuotientData
