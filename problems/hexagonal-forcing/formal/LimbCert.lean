import TwoSocket
import Mounted
import TailCheck

/-! Two frontier lower bounds certify a wing, including its interface
with the central part. An inactive end has no further implications. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
variable {h n m d k : ℕ} {S X L : List Pt} {b : Bool}
variable {R : Matrix m} {hop : Fin m → Fin m → Fin d}
variable {U V' : List (Row m)} {i j : Fin m}

namespace QuotientData
variable (T : QuotientData h n m d)

theorem score_open (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (t : ∀ v ∈ verts S.toFinset, Live T.inside v ∧ T.block v=i)
    (dst : simple R i b)
    (fst : Floor R (fullMask m) (fullMask m) k U=true)
    (snd : Floor R (absent i) (absent i) k V'=true) :
    UniformOn T.patch (verts S.toFinset) ∧ OpenCost T.patch (verts S.toFinset) (!b) k := by
  constructor
  · intro f e v x w y
    obtain ⟨g,_,z⟩ := T.read a f e
    rw [z _ (t v x).1,z _ (t w y).1,(t v x).2,(t w y).2]
  intro f h P s
  obtain ⟨g,z,l⟩ := T.read a f h
  have w := (T.links.same_states R hop arcs g).mp z
  have v : (P.image T.block).card < k := card_image_le.trans_lt s
  have e : ∃ r, OrderStates R.rel r ∧ (∀ u ∈ P.image T.block, r u=g u) ∧
      (r i=g i ∨ r i=(!b)) ∧ r ≠ g := by
    by_cases y : g i=b
    · obtain ⟨r,p,x,_,u⟩ := Frontier.alternative law fst w (by simp) v
      exact ⟨r,p,x,(by rw [y];cases r i <;> cases b <;> decide),u⟩
    have silent : ∀ u ∉ decode m (absent i), ∀ j, Frontier.dir R.rel u (g u) j → j=u := by
      intro u no
      have e : u=i := by simpa [absent,omit_bits] using no
      subst u
      rw [show g i=(!b) from (by decide : ∀ a b : Bool, a ≠ b → a=(!b)) _ _ y]
      exact quiet law dst
    obtain ⟨r,p,x,o,u⟩ := Frontier.alternative law snd w silent v
    exact ⟨r,p,x,.inl (o _ (excludes i)),u⟩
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

theorem limb_check (i : Fin m) (b : Bool) (R : Matrix m) (hop : Fin m → Fin m → Fin d)
    (U V' : List (Row m)) (L : List Pt)
    (pos : 0<h) (points : T.toLayout.lists L)
    (shell : T.Correct) (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (dst : simple R i b)
    (fst : Floor R (fullMask m) (fullMask m) k U=true)
    (snd : Floor R (absent i) (absent i) k V'=true)
    (list : same L (S++X)=true) (disj : ∀ p ∈ S, p ∉ X)
    (part : ∀ p ∈ S, ∀ d : I, T.block (corner p d)=i) :
    Limb S.toFinset X.toFinset (!b) k := by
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
    T.score_open a law arcs bound dst fst snd⟩
  obtain ⟨B,_,c,f⟩ := (T.toLayout.shell pos shell).flat
  have g : B=S.toFinset ∪ X.toFinset := by ext v;exact Iff.of_eq (congrFun (c.symm.trans eq) v)
  exact g ▸ f

end QuotientData
end Hex.Honey
