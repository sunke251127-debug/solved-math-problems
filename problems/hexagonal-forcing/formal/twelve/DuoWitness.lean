import DuoPlace
import RegionKey

/-! The checks below refer to coordinates of marked cells and to
the already verified order table of the long arm. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d : ℕ} {L S X Y : List Pt} {T : QuotientData h n m d}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j : Fin m} {p q : Pt}

theorem CenterTable.side (z : T.CenterTable L R hop)
    (a : X.toFinset.card=4) (b : ∀ u ∈ X, u ∈ L)
    (w : ∀ u ∈ L, ∀ d : I, Hits X (corner u d) ↔ T.block (corner u d)=i)
    (s : simple R i true) :
    SideEnd T.patch X.toFinset false := by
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
  change g y=if T.block y=i then false else r (T.block y)
  by_cases j : y ∈ verts X.toFinset
  · rw [if_pos ((mark y q).mp j),u y j]
  rw [if_neg (mt (mark y q).mpr j),t y q j,k y q]

def SplitCell (T : QuotientData h n m d) (L : List Pt) (p : Pt) :=
  p ∈ L ∧ ∃ d : I, T.block (corner p 0) ≠ T.block (corner p d)

theorem CenterTable.varies (z : T.CenterTable L R hop) (v : T.SplitCell L p) :
    Varies T.patch p := by
  obtain ⟨b,d,s⟩ := v
  refine ⟨?_,?_⟩
  · change T.inside p
    rw [T.toLayout.exact_cells z.layout]
    exact List.mem_toFinset.mpr b
  let i := T.block (corner p 0)
  let j := T.block (corner p d)
  have u : ∃ f, OrderStates R.rel f ∧ f i≠f j := by
    by_contra! q
    apply s
    exact (R.law z.law).anti
      (state_detect (R.law z.law) fun f t e => (q _ t).symm.trans e)
      (state_detect (R.law z.law) fun f t e => (q _ t).trans e)
  obtain ⟨f,t,y⟩ := u
  exact ⟨_,T.write z.good ((T.links.same_states R hop z.paths f).mpr t),
    _,mem_corners.mpr ⟨0,rfl⟩,_,mem_corners.mpr ⟨d,rfl⟩,y⟩

def SpokeTest (T : QuotientData h n m d) (L S : List Pt) (p q : Pt) :=
  Adj p q ∧ T.SplitCell L q ∧ ∃ x ∈ S, Adj q x

theorem CenterTable.spoke (z : T.CenterTable L R hop) (v : T.SpokeTest L S p q) :
    Spoke T.patch p S.toFinset := by
  obtain ⟨a,b,x,t,d⟩ := v
  exact ⟨_,a,z.varies b,_,List.mem_toFinset.mpr t,d⟩

theorem CenterTable.marked (z : T.CenterTable L R hop)
    (e : L.toFinset=basePair.toFinset ∪ S.toFinset)
    (a : SideEnd T.patch X.toFinset false)
    (b : SideEnd T.patch Y.toFinset false)
    (r : Disjoint (verts basePair.toFinset) (verts X.toFinset))
    (t : Disjoint (verts basePair.toFinset) (verts Y.toFinset))
    (g : Disjoint (verts X.toFinset) (verts Y.toFinset))
    (p u v w : Pt)
    (h : T.SplitCell L p) (f : T.SpokeTest L basePair p u)
    (l : T.SpokeTest L X p v) (s : T.SpokeTest L Y p w) :
    MarkedLimb basePair.toFinset S.toFinset false := by
  have y := T.toLayout.exact_cells z.layout
  rw [e] at y
  exact ⟨T.patch,y,T.toMesh.physical z.good.valid,_,_,_,a,b,r,t,g,
    z.varies h,z.spoke f,z.spoke l,z.spoke s⟩

end Hex.Honey.QuotientData
