import ConnectTail
import TollFloor

/-! Two marked coordinates determine the connector lower bound on the quotient. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {h n m d k z : ℕ} {A S X Y Z : Finset Pt} {L : List Pt}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}
  {T : QuotientData h n m d} {f : State} {g : Fin m → Bool}

theorem CenterTable.connector (e : T.CenterTable L R hop)
    (c : T.Socket Z j) (a : S ∪ X=L.toFinset)
    (d : Disjoint S X) (q : Z ⊆ X) (sep : Apart S Z)
    (cell : ∀ v ∈ verts S, T.block v=i)
    (s : simple R i false) (t : simple R j false) (ne : j≠i)
    (ni : i ∉ decode m z) (nj : j ∉ decode m z)
    (live : (verts S).Nonempty)
    (p : Discounts R z (fun g => k-debit (g j)-debit (g i))) : Connector S X Z k := by
  let W := (verts L.toFinset).filter (fun v => T.block v=i)
  have eq := T.toLayout.exact_cells e.layout
  have wm {v} : v ∈ W ↔ Live T.inside v ∧ T.block v=i := by
    rw [eq,← live_repr]
    exact mem_filter
  have sub : verts S ⊆ W := by
    intro v m
    apply mem_filter.mpr
    exact ⟨verts_mono (show S ⊆ L.toFinset by rw [← a];exact subset_union_left) m,cell _ m⟩
  refine ⟨by rw [a];exact e.flat,d,c.flat,q,sep,T.patch,W,eq.trans (congrArg areaOf a.symm),
    T.toMesh.physical e.good.valid,sub,fun _ n => (wm.mp n).1,?_,?_,?_,
    T.socket_held e.good c,T.socket_allows e.good e.law e.paths c t,?_⟩
  · exact disjoint_left.mpr (fun v m r => ne (((c.mark _ (c.sub _ m)).mp m).symm.trans (wm.mp r).2))
  · intro f m v l u b
    obtain ⟨g,_,y⟩ := T.read e.good f m
    rw [y _ (wm.mp l).1,y _ (wm.mp b).1,(wm.mp l).2,(wm.mp b).2]
  · intro f b g delta fixed
    obtain ⟨r,l,o⟩ := T.read e.good f b
    have z := Frontier.relax e.law s ((T.links.same_states R hop e.paths r).mp l)
    apply (T.write e.good ((T.links.same_states R hop e.paths _).mpr z)).eqOn
      (T.toMesh.physical e.good.valid)
    intro u m
    change g u=if T.block u=i then true else r (T.block u)
    by_cases y : u ∈ W
    · rw [if_pos (wm.mp y).2,fixed u y]
    rw [if_neg (fun w => y (wm.mpr ⟨m,w⟩)),delta u m y,o u m]
  refine e.discount (target:=fun f => k-toll (verts Z) true f-toll (verts S) true f) ?_ ?_ p ?_
  · intro v m
    exact (mem_union.mp m).elim (c.sub _) (fun r => (wm.mp r).1)
  · intro v m
    rcases mem_union.mp m with y|y
    · rw [(c.mark _ (c.sub _ y)).mp y]
      exact nj
    rw [(wm.mp y).2]
    exact ni
  intro f g y
  dsimp only
  have h (v) (m : v ∈ verts S) : f v=g i :=
    (y v (wm.mp (sub m)).1).trans (congrArg g (cell _ m))
  have t : toll (verts S) true f=debit (g i) := by
    have sameValue : (∀ v ∈ verts S, f v=true) ↔ g i=true := by
      constructor
      · intro w
        obtain ⟨v,m⟩ := live
        exact (h v m).symm.trans (w v m)
      exact fun w v m => (h v m).trans w
    simp only [toll,debit,sameValue]
  rw [c.charge e.good y,t]

end Hex.Honey.QuotientData
