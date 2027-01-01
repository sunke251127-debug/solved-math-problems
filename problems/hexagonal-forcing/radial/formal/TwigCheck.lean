import TwigRack

/-! Use the interior certificate with the inlet mark retained but excluded from counted pins. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Frontier
variable {m a z k : ℕ} {R : Matrix m} {rows : List (Row m)}
variable {h n d : ℕ} {T : QuotientData h n m d} {B : List Pt}
  {L : List (Gate m)} {x : Gate m} {f : State} {g : Fin m → Bool}
  {hop : Fin m → Fin m → Fin d}

variable {S X : Finset Pt} {i : Fin m}

theorem rack_bound (r : T.CenterTable B R hop) (w : Floor R a z k rows=true)
    (ready : ∀ x ∈ L, x.Ready R a) (complete : ∀ i ∉ decode m a, ∃ x ∈ L, x.mark=i)
    (skip : ∀ x ∈ L, x.mark ∉ decode m z)
    (sock : ∀ x ∈ L, T.Socket x.plug.area x.mark)
    (ni : i ∉ decode m z)
    (ok : Legal T.patch f) :
    HeldAt T.patch (locked (L.map Gate.plug) ∪
      (verts B.toFinset).filter (fun v => T.block v=i)) (k-owed f (L.map Gate.plug)) f := by
  intro S t
  obtain ⟨g,u,l⟩ := T.read r.good f ok
  rw [fees r.good sock l] at t
  have leg := (T.links.same_states R hop r.paths g).mp u
  have sz : (S.image T.block).card < k-(losses L g).length := card_image_le.trans_lt t
  obtain ⟨q,h,y,o,j⟩ := keep_gates r.law w ready complete leg sz
  refine ⟨_,T.write r.good ((T.links.same_states R hop r.paths q).mpr h),
    fun v m i => (y _ (mem_image_of_mem _ m)).trans (l v i).symm,?_,?_⟩
  · obtain ⟨i,diff⟩ := Function.ne_iff.mp j
    obtain ⟨v,b⟩ := T.rep r.good i
    exact ⟨_,v,by rw [Function.comp_apply,l _ v,b];exact diff⟩
  intro v m
  rcases mem_union.mp m with h|h
  · obtain ⟨p,rp,s⟩ := locked_iff.mp h
    obtain ⟨x,e,rfl⟩ := List.mem_map.mp rp
    have y' := (sock _ e).sub _ s
    have u' := ((sock _ e).mark _ y').mp s
    exact (o _ (by rw [u'];exact skip _ e)).trans (l _ y').symm

  obtain ⟨p,rp⟩ := mem_filter.mp h
  have y : Live T.inside v := by
    rw [T.toLayout.exact_cells r.layout,← live_repr]
    exact p
  exact (o _ (by rw [rp];exact ni)).trans (l v y).symm

theorem build_rack (r : T.CenterTable B R hop) (w : Floor R a z k rows=true)
    (ready : ∀ x ∈ L, x.Ready R a) (complete : ∀ i ∉ decode m a, ∃ x ∈ L, x.mark=i)
    (skip : ∀ x ∈ L, x.mark ∉ decode m z)
    (sock : ∀ x ∈ L, T.Socket x.plug.area x.mark)
    (sub : ∀ x ∈ L, x.plug.area ⊆ X) (diff : ∀ x ∈ L, x.mark≠i)
    (eqB : S ∪ X=B.toFinset) (d : Disjoint S X)
    (cell : ∀ v ∈ verts S, T.block v=i)
    (j : simple R i false) (ni : i ∉ decode m z) :
    Rack S X (L.map Gate.plug) k := by
  let W := (verts B.toFinset).filter (fun v => T.block v=i)
  have eq := T.toLayout.exact_cells r.layout
  have wm {v} : v ∈ W ↔ Live T.inside v ∧ T.block v=i := by
    rw [eq,← live_repr]
    exact mem_filter
  have input : verts S ⊆ W := by
    intro v m
    apply mem_filter.mpr
    exact ⟨verts_mono (show S ⊆ B.toFinset by rw [← eqB];exact subset_union_left) m,cell _ m⟩
  refine ⟨by rw [eqB];exact r.flat,d,?_,T.patch,W,eq.trans (congrArg areaOf eqB.symm),
    T.toMesh.physical r.good.valid,input,fun _ n => (wm.mp n).1,?_,?_,?_,?_,
    fun _ b => rack_bound r w ready complete skip sock ni b⟩
  · intro p m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    exact ⟨(sock _ u).flat,sub _ u⟩
  · apply disjoint_left.mpr
    intro v h m
    obtain ⟨p,o,pv⟩ := locked_iff.mp h
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp o
    exact diff x u ((((sock _ u).mark _ ((sock _ u).sub _ pv)).mp pv).symm.trans (wm.mp m).2)
  · intro f m v l u b
    obtain ⟨g,_,y⟩ := T.read r.good f m
    rw [y _ (wm.mp l).1,y _ (wm.mp b).1,(wm.mp l).2,(wm.mp b).2]
  · intro f b g delta fixed
    obtain ⟨v,l,o⟩ := T.read r.good f b
    have e := Frontier.relax r.law j ((T.links.same_states R hop r.paths v).mp l)
    apply (T.write r.good ((T.links.same_states R hop r.paths _).mpr e)).eqOn
      (T.toMesh.physical r.good.valid)
    intro u m
    change g u=if T.block u=i then true else v (T.block u)
    by_cases y : u ∈ W
    · rw [if_pos (wm.mp y).2,fixed u y]
    rw [if_neg (fun z => y (wm.mpr ⟨m,z⟩)),delta u m y,o u m]
  intro p m
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp m
  refine ⟨T.socket_held r.good (sock _ e),?_⟩
  simpa only [Bool.not_not] using
    T.socket_allows r.good r.law r.paths (sock _ e) (ready _ e).quiet

end Radial
end Hex.Honey
