import RadialCredit
import PayBranch

/-! Check every attachment by a single computation on the interior of a matching quotient. -/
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

theorem one_fee (h : T.Good) (s : T.Socket x.plug.area x.mark)
    (read : ∀ v, Live T.inside v → f v=g (T.block v)) :
    toll (verts x.plug.area) x.plug.bit f =
      if g x.mark=x.plug.bit then 0 else 1 := by
  have t : (∀ v ∈ verts x.plug.area, f v=x.plug.bit) ↔ g x.mark=x.plug.bit := by
    constructor
    · intro l
      obtain ⟨u,r⟩ := T.rep h x.mark
      exact (congrArg g r).symm.trans ((read _ u).symm.trans (l _ ((s.mark _ u).mpr r)))
    intro v u m
    rw [read _ (s.sub _ m),(s.mark _ (s.sub _ m)).mp m,v]
  simp only [toll,t]

theorem fees (h : T.Good) (s : ∀ x ∈ L, T.Socket x.plug.area x.mark)
    (read : ∀ v, Live T.inside v → f v=g (T.block v)) :
    owed f (L.map Gate.plug)=(losses L g).length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have t := ih (fun y m => s _ (List.mem_cons_of_mem _ m))
    rw [List.map_cons,owed,one_fee h (s _ List.mem_cons_self) read,t]
    unfold losses
    by_cases p : g x.mark=x.plug.bit
    · simp [p]
    have q : (g x.mark != x.plug.bit)=true := bne_iff_ne.mpr p
    simp only [if_neg p,List.filter_cons,q,if_true,List.length_cons,Nat.add_comm]

theorem site_bound (r : T.CenterTable B R hop) (w : Floor R a z k rows=true)
    (ready : ∀ x ∈ L, x.Ready R a) (complete : ∀ i ∉ decode m a, ∃ x ∈ L, x.mark=i)
    (skip : ∀ x ∈ L, x.mark ∉ decode m z)
    (sock : ∀ x ∈ L, T.Socket x.plug.area x.mark)
    (ok : Legal T.patch f) :
    HeldAt T.patch (locked (L.map Gate.plug)) (k-owed f (L.map Gate.plug)) f := by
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
  obtain ⟨p,rp,s⟩ := locked_iff.mp m
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp rp
  have y' := (sock _ e).sub _ s
  have u' := ((sock _ e).mark _ y').mp s
  exact (o _ (by rw [u'];exact skip _ e)).trans (l _ y').symm

theorem from_table (r : T.CenterTable B R hop) (w : Floor R a z k rows=true)
    (ready : ∀ x ∈ L, x.Ready R a) (complete : ∀ i ∉ decode m a, ∃ x ∈ L, x.mark=i)
    (skip : ∀ x ∈ L, x.mark ∉ decode m z) (sock : ∀ x ∈ L, T.Socket x.plug.area x.mark)
    (sub : ∀ x ∈ L, x.plug.area ⊆ B.toFinset) : Stand B.toFinset (L.map Gate.plug) k := by
  refine ⟨r.flat,?_,_,T.toLayout.exact_cells r.layout,T.toMesh.physical r.good.valid,?_,
    fun _ b => site_bound r w ready complete skip sock b⟩
  · intro p m
    obtain ⟨x,q,rfl⟩ := List.mem_map.mp m
    exact ⟨(sock _ q).flat,sub _ q⟩
  intro p m
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp m
  refine ⟨T.socket_held r.good (sock _ e),?_⟩
  simpa only [Bool.not_not] using
    T.socket_allows r.good r.law r.paths (sock _ e) (ready _ e).quiet

end Radial
end Hex.Honey
