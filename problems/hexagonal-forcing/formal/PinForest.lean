import SpectrumCheck
import SmallBlock

/-! Short upper certificates for the forcing number. A root records one
chosen vertex. Each other matched pair receives its value from a pair
of smaller height, using a side of a face as the implication. -/
namespace Hex.Honey
open Finset
variable {h n r k : ℕ} {L : List Pt}

theorem Layout.lists.eq {T : Layout h} (w : T.lists L) :
    T.inside=(· ∈ L.toFinset) := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_of_getElem? (w.2 i))
  intro a
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp a)
  refine ⟨⟨i.val,w.1 ▸ i.isLt⟩,?_⟩
  exact Option.some.inj ((w.2 _).symm.trans (List.getElem?_eq_getElem i.isLt))

namespace Mesh
structure Forest (h n r : ℕ) where
  sign : Fin n → Bool
  root : Fin r → Fin n
  rank : Fin n → ℕ
  face : Fin n → Fin h
  side : Fin n → Fin 6

variable (T : Mesh h n) (F : Forest h n r)

def Follows : Prop := ∀ i : Fin n, (∃ j, F.root j=i) ∨
  let bySide := T.idAt (F.face i) (F.side i)
  let p := bySide (F.sign i)
  bySide (!F.sign i)=i ∧ F.sign p=F.sign i ∧ F.rank p < F.rank i

theorem fixed (z : T.Follows F) {g : Fin n → Bool} (m : T.Monotone g)
    (roots : ∀ j, g (F.root j)=F.sign (F.root j)) (i : Fin n) : g i=F.sign i := by
  have go (a : ℕ) (i) (b : F.rank i=a) : g i=F.sign i := by
    induction a using Nat.strong_induction_on generalizing i with
    | h a ih =>
      rcases z i with ⟨j,rfl⟩|v
      · exact roots j
      dsimp only at v
      obtain ⟨t,u,w⟩ := v
      have e := (ih _ (w.trans_eq b) _ rfl).trans u
      have d := m (F.face i) (F.side i)
      cases c : F.sign i
      · rw [c] at t e
        rw [show T.idAt (F.face i) (F.side i) true=i from t] at d
        exact Bool.eq_false_iff.mpr (fun y => Bool.noConfusion (e.symm.trans (d y)))
      rw [c] at t e
      rw [show T.idAt (F.face i) (F.side i) false=i from t] at d
      exact d e
  exact go _ i rfl

theorem seed_bound (w : T.Verified) (a : T.Monotone F.sign) (z : T.Follows F) :
    Witness T.inside r := by
  let M := univ.image fun i => (T.pt i true,T.pt i false)
  have l : Named T.patch M := by
    intro p q
    simp [M,patch]
  have d := T.physical w
  have m := T.write w a
  let u := fun i => (F.sign i,T.pt i (F.sign i))
  have live (i) : Live T.inside (u i) := by
    dsimp [u]
    cases F.sign i
    · exact white (T.exists_pair w i)
    exact black (T.exists_pair w i)
  let S := univ.image (u ∘ F.root)
  refine ⟨_,S,selected_max d l m,?_,?_,?_⟩
  · intro v t
    obtain ⟨j,_,rfl⟩ := mem_image.mp t
    exact (selected_iff d l m _).mpr ⟨live _,congrArg F.sign (w.1 _ _)⟩
  · exact card_image_le.trans (by simp)
  intro X h sub
  have m' := truth_legal d l h
  obtain ⟨g,o,p⟩ := T.read w _ m'
  have root (j) : g (F.root j)=F.sign (F.root j) := by
    have b : u (F.root j) ∈ X := sub (mem_image_of_mem (u ∘ F.root) (mem_univ j))
    have t := p _ (live (F.root j))
    dsimp only [u] at t
    rw [w.1] at t
    exact t.symm.trans ((truth_mem _).mpr b)
  rw [← truth_selected d l h]
  ext v
  rw [selected_iff d l m',selected_iff d l m]
  exact and_congr_right fun q => by
    rw [p v q,T.fixed F z o root,Function.comp_apply]

theorem exclude (x : r < k) (u : T.toLayout.lists L) (w : T.Verified)
    (a : T.Monotone F.sign) (z : T.Follows F) : ¬ Optimal L.toFinset k := by
  have g := T.seed_bound F w a z
  rw [u.eq] at g
  intro m
  exact (not_le.mpr x) (m.2.2.1 ▸ (witness_iff _ _).mp g)

end Mesh
end Hex.Honey
