import Basics
/-!
An arbitrary bipartite graph with its two shores indexed by the same finite type.
The perfect matching is the diagonal. Selected vertices are actual pairs (i, colour).
No partial order, reachability or plane embedding is assumed here.
-/
namespace Hex.Bipartite
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}

def Independent (E : V → V → Prop) (S : Finset (V × Bool)) : Prop :=
  ∀ i j, E i j → (i,true) ∈ S → (j,false) ∉ S

def Maximum (E : V → V → Prop) (S : Finset (V × Bool)) : Prop :=
  Independent E S ∧ ∀ T, Independent E T → T.card ≤ S.card

def lift (f : V → Bool) : Finset (V × Bool) := univ.image fun i => (i,f i)

@[simp] theorem mem_lift {p : V × Bool} {f : V → Bool} :
    p ∈ lift f ↔ f p.1 = p.2 := by
  rcases p with ⟨i,t⟩
  simp [lift]

theorem lift_card (f : V → Bool) : (lift f).card = Fintype.card V := by
  unfold lift
  rw [card_image_of_injective _ (by intro x y h; exact congrArg Prod.fst h)]
  exact card_univ

theorem lift_inj {f g : V → Bool} (h : lift f = lift g) : f = g := by
  funext v
  exact (mem_lift (p := (v,g v)) (f := f)).mp (by rw [h]; simp)

theorem lift_indep {f : V → Bool} :
    Independent E (lift f) ↔ OrderStates E f := by
  simp only [Independent, OrderStates, mem_lift]
  simp

theorem independent_bound (diag : ∀ i, E i i) {S : Finset (V × Bool)}
    (h : Independent E S) : S.card ≤ Fintype.card V := by
  let f : V → Bool := fun v => decide ((v,true) ∈ S)
  have sub : S ⊆ lift f := by
    rintro ⟨i,b⟩ hi
    cases b with
    | true => exact mem_lift.mpr (decide_eq_true hi)
    | false =>
      have hn : (i,true) ∉ S := fun ht => h i i (diag i) ht hi
      exact mem_lift.mpr (decide_eq_false hn)
  exact (card_le_card sub).trans_eq (lift_card _)

theorem maximum_iff_lift (diag : ∀ i, E i i) {S : Finset (V × Bool)} :
    Maximum E S ↔ ∃ f, OrderStates E f ∧ S = lift f := by
  constructor
  · rintro ⟨hind,hm⟩
    let f : V → Bool := fun v => decide ((v,true) ∈ S)
    have sub : S ⊆ lift f := by
      rintro ⟨i,b⟩ hi
      cases b with
      | true => exact mem_lift.mpr (decide_eq_true hi)
      | false =>
        have hn : (i,true) ∉ S := fun ht => hind i i (diag i) ht hi
        exact mem_lift.mpr (decide_eq_false hn)
    have ha := hm (lift (fun _ => true)) (lift_indep.mpr (by intro _ _ _ _; rfl))
    rw [lift_card] at ha
    have hs := eq_of_subset_of_card_le sub ((lift_card _).le.trans ha)
    exact ⟨f,lift_indep.mp (hs ▸ hind),hs⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨lift_indep.mpr hf,fun _ hi => (independent_bound diag hi).trans_eq (lift_card f).symm⟩

def VertexWitness (E : V → V → Prop) (n : ℕ) : Prop :=
  ∃ I W : Finset (V × Bool), Maximum E I ∧ W ⊆ I ∧ W.card ≤ n ∧
    ∀ J, Maximum E J → W ⊆ J → J = I

theorem forcing_iff (diag : ∀ i, E i i) (n : ℕ) :
    VertexWitness E n ↔ Upper (OrderStates E) n := by
  constructor
  · rintro ⟨I,W,hI,sub,hn,hun⟩
    obtain ⟨f,hf,rfl⟩ := (maximum_iff_lift diag).mp hI
    refine ⟨f,hf,W.image Prod.fst,?_,card_image_le.trans hn⟩
    intro g hg heq
    apply lift_inj
    apply hun _ ((maximum_iff_lift diag).mpr ⟨g,hg,rfl⟩)
    intro v hv
    have h := heq v.1 (mem_image_of_mem _ hv)
    exact mem_lift.mpr (h.symm.trans (mem_lift.mp (sub hv)))
  · rintro ⟨f,hf,S,hS,hn⟩
    refine ⟨lift f,S.image (fun i => (i,f i)),(maximum_iff_lift diag).mpr ⟨f,hf,rfl⟩,
      image_mono (fun i => (i,f i)) (subset_univ S),card_image_le.trans hn,?_⟩
    intro J hJ sub
    obtain ⟨g,hg,rfl⟩ := (maximum_iff_lift diag).mp hJ
    apply congrArg lift
    apply hS g hg
    intro v hv
    exact (mem_lift.mp (sub (mem_image_of_mem _ hv))).symm

end Hex.Bipartite
