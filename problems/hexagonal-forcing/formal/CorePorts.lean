import LimbCert

/-! Certify the closed ports of a central piece with their exact
geometric support. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
variable {h n m d k : ℕ} {S X L : List Pt} {b c : Bool}
variable {R : Matrix m} {hop : Fin m → Fin m → Fin d}
variable {U V' : List (Row m)} {i j : Fin m}

namespace QuotientData
variable (T : QuotientData h n m d)

structure Socket (S : Finset Pt) (i : Fin m) : Prop where
  flat : Flat S
  sub : ∀ v ∈ verts S, Live T.inside v
  mark : ∀ v, Live T.inside v → (v ∈ verts S ↔ T.block v=i)

def Hits (S : List Pt) (v : V) := ∃ p ∈ S, ∃ j : I, corner p j=v

theorem hits_iff {v} : Hits S v ↔ v ∈ verts S.toFinset := by
  simp only [Hits,mem_verts,List.mem_toFinset,mem_corners]

theorem socket_at {s : Seat} (ls : T.toLayout.lists L)
    (adj : Adj (Seat.lo s) (Seat.hi s)) (sub : ∀ p ∈ Seat.cap s, p ∈ L)
    (z : ∀ p ∈ L, ∀ d : I, Hits (Seat.cap s) (corner p d) ↔ T.block (corner p d)=i) :
    T.Socket (Seat.cap s).toFinset i := by
  have e := T.toLayout.exact_cells ls
  refine ⟨by rw [Seat.cap_set];exact flat_pair adj,?_,?_⟩
  · intro v a
    rw [e,← live_repr]
    exact verts_mono (fun _ h => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp h))) a
  intro v h
  rw [e,← live_repr] at h
  obtain ⟨p,w,x⟩ := mem_verts.mp h
  obtain ⟨a,rfl⟩ := mem_corners.mp x
  rw [← hits_iff]
  exact z _ (List.mem_toFinset.mp w) a

theorem socket_held {S : Finset Pt} (a : T.Good) (s : T.Socket S i) : Held T.patch (verts S) := by
  rintro p q ⟨u,rfl,rfl⟩
  have h := T.toMesh.exists_pair a.valid u
  rw [s.mark _ (black h),s.mark _ (white h)]
  simp only [block,B,W,a.valid.1]

theorem socket_allows {S : Finset Pt} (a : T.Good) (law : R.legal)
    (arcs : T.links.accounts R hop) (s : T.Socket S i) (o : simple R i b) :
    Permits T.patch (verts S) (!b) := by
  intro f h g e z
  obtain ⟨r,w,t⟩ := T.read a f h
  have v := Frontier.relax law o ((T.links.same_states R hop arcs r).mp w)
  apply (T.write a ((T.links.same_states R hop arcs _).mpr v)).eqOn (T.toMesh.physical a.valid)
  intro u m
  change g u=if T.block u=i then !b else r (T.block u)
  by_cases y : u ∈ verts S
  · rw [if_pos ((s.mark u m).mp y),z u y]
  rw [if_neg (mt (s.mark u m).mpr y),e u m y,t u m]

theorem fixed_two {S X : Finset Pt} (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (s : T.Socket S i) (x : T.Socket X j)
    (v : Floor R (fullMask m) (neither i j) k U=true) :
    FixedCost T.patch (verts S ∪ verts X) k := by
  intro f h P t
  obtain ⟨g,z,l⟩ := T.read a f h
  have w := (T.links.same_states R hop arcs g).mp z
  have y : (P.image T.block).card < k := card_image_le.trans_lt t
  obtain ⟨r,p,q,o,u⟩ := Frontier.alternative law v w (by simp) y
  refine ⟨_,T.write a ((T.links.same_states R hop arcs r).mpr p),
    fun v d m => (q _ (mem_image_of_mem _ d)).trans (l v m).symm,?_,?_⟩
  · obtain ⟨g,gap⟩ := Function.ne_iff.mp u
    obtain ⟨c,y⟩ := T.rep a g
    exact ⟨_,c,by rw [Function.comp_apply,l _ c,y];exact gap⟩
  intro v h
  rcases mem_union.mp h with h|h
  · rw [Function.comp_apply,l _ (s.sub _ h),(s.mark _ (s.sub _ h)).mp h,o _ (other_fixed i j).1]
  rw [Function.comp_apply,l _ (x.sub _ h),(x.mark _ (x.sub _ h)).mp h,o _ (other_fixed i j).2]

end QuotientData
end Hex.Honey
