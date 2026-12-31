import Charged
import FrameReady

/-! When the port is not quiet, either some pin hits its quotient
class, or we can change the class itself. One table suffices. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
variable {h n m d k : ℕ} {S X L : List Pt} {b : Bool}
variable {R : Matrix m} {hop : Fin m → Fin m → Fin d}
variable {U V' : List (Row m)} {i j : Fin m}

namespace QuotientData
variable (T : QuotientData h n m d)

theorem score_credit (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (t : ∀ v ∈ verts S.toFinset, Live T.inside v ∧ T.block v=i)
    (dst : simple R i b)
    (fst : Floor R (fullMask m) (absent i) k U=true) :
    UniformOn T.patch (verts S.toFinset) ∧
    ∀ f, Legal T.patch f → FreeAt T.patch (verts S.toFinset) (!b)
      (k+toll (verts S.toFinset) (!b) f) f := by
  constructor
  · intro f e v x w y
    obtain ⟨g,_,z⟩ := T.read a f e
    rw [z _ (t v x).1,z _ (t w y).1,(t v x).2,(t w y).2]
  intro f h P s
  obtain ⟨g,z,l⟩ := T.read a f h
  have w := (T.links.same_states R hop arcs g).mp z
  have v : (P.image T.block).card < k+toll (verts S.toFinset) (!b) f :=
    card_image_le.trans_lt s
  have e : ∃ r, OrderStates R.rel r ∧ (∀ u ∈ P.image T.block, r u=g u) ∧
      (r i=g i ∨ r i=(!b)) ∧ r ≠ g := by
    by_cases q : ((P.image T.block).erase i).card<k
    · obtain ⟨r,p,x,o,u⟩ := Frontier.alternative law fst w (by simp) q
      have ei := o _ (excludes i)
      refine ⟨r,p,fun j m => ?_,.inl ei,u⟩
      by_cases f : j=i
      · exact f ▸ ei
      exact x _ (mem_erase.mpr ⟨f,m⟩)
    have lim : toll (verts S.toFinset) (!b) f ≤ 1 := by unfold toll;split <;> omega
    have miss : i ∉ P.image T.block := by
      intro y
      rw [card_erase_of_mem y] at q
      have := card_pos.mpr (show (P.image T.block).Nonempty from ⟨_,y⟩)
      omega
    have diff : g i ≠ (!b) := by
      intro d
      have zero : toll (verts S.toFinset) (!b) f = 0 := by
        apply if_pos
        intro v e
        rw [l _ (t v e).1,(t v e).2,d]
      rw [erase_eq_of_notMem miss] at q
      omega
    refine ⟨_,Frontier.relax law dst w,fun j m => if_neg (fun e : j=i => miss (e ▸ m)),
      .inr (if_pos rfl),fun e => diff ?_⟩
    exact (congrFun e i).symm.trans (if_pos rfl)
  obtain ⟨r,p,x,o,u⟩ := e
  refine ⟨_,T.write a ((T.links.same_states R hop arcs r).mpr p),
    fun v q hm => (x _ (mem_image_of_mem _ q)).trans (l v hm).symm,?_,?_⟩
  · obtain ⟨j,gap⟩ := Function.ne_iff.mp u
    obtain ⟨c,y⟩ := T.rep a j
    exact ⟨_,c,by rw [Function.comp_apply,l _ c,y];exact gap⟩
  rcases o with o|o
  · left
    intro v q
    rw [Function.comp_apply,l _ (t v q).1,(t v q).2,o]
  right
  intro v q
  rw [Function.comp_apply,(t v q).2,o]

theorem credit_check (i : Fin m) (b : Bool) (R : Matrix m) (hop : Fin m → Fin m → Fin d)
    (U : List (Row m)) (L : List Pt)
    (pos : 0<h) (points : T.toLayout.lists L)
    (shell : T.Correct) (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (dst : simple R i b)
    (fst : Floor R (fullMask m) (absent i) k U=true)
    (list : same L (S++X)=true) (disj : ∀ p ∈ S, p ∉ X)
    (part : ∀ p ∈ S, ∀ d : I, T.block (corner p d)=i) :
    BranchCredit S.toFinset X.toFinset (!b) k := by
  have r := same_iff.mp list
  rw [List.toFinset_append] at r
  have eq := T.toLayout.exact_cells points
  rw [r] at eq
  have bound (v) (u : v ∈ verts S.toFinset) :
      Live T.inside v ∧ T.block v=i := by
    constructor
    · rw [eq,← live_repr]
      exact verts_mono subset_union_left u
    obtain ⟨p,w,z⟩ := mem_verts.mp u
    obtain ⟨y,rfl⟩ := mem_corners.mp z
    exact part _ (List.mem_toFinset.mp w) y
  refine ⟨?_,disjoint_left.mpr (fun _ u v => disj _ (List.mem_toFinset.mp u)
    (List.mem_toFinset.mp v)),_,eq,T.toMesh.physical a.valid,
    T.score_credit a law arcs bound dst fst⟩
  obtain ⟨B,_,c,f⟩ := (T.toLayout.shell pos shell).flat
  have g : B=S.toFinset ∪ X.toFinset := by ext v;exact Iff.of_eq (congrFun (c.symm.trans eq) v)
  exact g ▸ f

end QuotientData
end Hex.Honey
