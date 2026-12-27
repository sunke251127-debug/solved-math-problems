import PrivatePins

/-! One root is free when the colour of all vertices of a boundary
piece is prescribed. Other roots are counted in the conditional cost. -/
namespace Hex.Honey
open Finset
namespace Mesh
variable {h n r : ℕ} {L : List Pt} {c : Bool}
variable (T : Mesh h n) (F : Forest h n (r+1))

def Rooted (P : List Pt) (c : Bool) : Prop :=
  (∀ p ∈ P, p ∈ List.ofFn T.cell ∧ ∀ j : I, F.sign (T.index (corner p j))=c) ∧
    B (T.pt (F.root 0) true) ∈ verts P.toFinset

theorem anchored (P : List Pt) (u : T.toLayout.lists L) (w : T.Verified)
    (a : T.Monotone F.sign) (z : T.Follows F) (x : T.Rooted F P c) :
    Anchored L.toFinset (verts P.toFinset) c r := by
  have atP (v) (y : v ∈ verts P.toFinset) :
      Live T.inside v ∧ F.sign (T.index v)=c := by
    obtain ⟨p,s,t⟩ := mem_verts.mp y
    obtain ⟨i,rfl⟩ := mem_corners.mp t
    obtain ⟨m,l⟩ := x.1 _ (List.mem_toFinset.mp s)
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
    have b : T.cell j ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_of_getElem? (u.2 j))
    refine ⟨?_,l i⟩
    rw [u.eq]
    exact (live_repr ..).mp (has_vertex b i)
  let M := univ.image fun i => (T.pt i true,T.pt i false)
  have l : Named T.patch M := by
    intro p q
    simp [M,patch]
  have d := T.physical w
  have m := T.write w a
  let mark := fun i => (F.sign i,T.pt i (F.sign i))
  have live (i) : Live T.inside (mark i) := by
    dsimp [mark]
    cases F.sign i
    · exact white (T.exists_pair w i)
    exact black (T.exists_pair w i)
  let S := univ.image (fun j : Fin r => mark (F.root j.succ))
  let X := selected M (F.sign ∘ T.index)
  have max : Maximum (· ∈ L.toFinset) X := by
    rw [← u.eq]
    exact selected_max d l m
  refine ⟨X,S,max,?_,?_,card_image_le.trans (by simp),?_⟩
  · intro v t
    obtain ⟨y,b⟩ := atP _ t
    unfold X
    change Live T.patch.C v at y
    rw [selected_iff d l m,and_iff_right y,Function.comp_apply,b,eq_comm]
  · intro v t
    obtain ⟨j,_,rfl⟩ := mem_image.mp t
    exact (selected_iff d l m _).mpr ⟨live _,congrArg F.sign (w.1 _ _)⟩
  intro Y y b s
  rw [← u.eq] at y
  have m' := truth_legal d l y
  obtain ⟨g,o,p⟩ := T.read w _ m'
  have root (j) : g (F.root j)=F.sign (F.root j) := by
    induction j using Fin.cases with
    | zero =>
      let v := B (T.pt (F.root 0) true)
      obtain ⟨f,i⟩ := atP v x.2
      have val : truth Y v=c := by
        have q : truth Y v=true ↔ true=c := (truth_mem v).trans (b _ x.2)
        exact Bool.eq_iff_iff.mpr (q.trans eq_comm)
      have t := (p _ f).symm.trans val
      change g (T.index (true,T.pt (F.root 0) true))=c at t
      change F.sign (T.index (true,T.pt (F.root 0) true))=c at i
      rw [w.1] at t i
      exact t.trans i.symm
    | succ j =>
      have q : mark (F.root j.succ) ∈ Y := s (mem_image_of_mem
        (fun j : Fin r => mark (F.root j.succ)) (mem_univ j))
      have t := p _ (live (F.root j.succ))
      dsimp only [mark] at t
      rw [w.1] at t
      exact t.symm.trans ((truth_mem _).mpr q)
  rw [← truth_selected d l y]
  ext v
  unfold X
  rw [selected_iff d l m',selected_iff d l m]
  exact and_congr_right fun q => by
    rw [p v q,T.fixed F z o root,Function.comp_apply]

end Mesh
end Hex.Honey
