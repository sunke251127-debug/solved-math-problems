import JointNumber
import KeyPartition
import BoardCaps

/-! The number of joint congruence classes with a prescribed coefficient
function, independent of the chosen complete system of representatives. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ} {S T Z : Stock} {v : List ℤ}
variable {A : Finset Pt} {u : List ℤ} {f g : ℕ → ℕ}

noncomputable def jointMultiplicity (k : ℕ) (f : ℕ → ℕ) :=
  Fintype.card {i : Fin (jointN k) // frequency ((jointN_complete k).choose i)=f}

section
variable {α β : Type} [Fintype α] [Fintype β] {F : α → Finset Pt} {G : β → Finset Pt}

theorem multiplicity_bound (p : ∀ i, JointOptimal (F i) k)
    (x : ∀ i j, Congruent (F i) (F j) → i=j)
    (q : ∀ A, JointOptimal A k → frequency A=f → ∃ i, Congruent (G i) A)
    (v : ∀ i, frequency (F i)=f) : Fintype.card α ≤ Fintype.card β := by
  choose r t using fun i => q _ (p i) (v i)
  have inj : Function.Injective r := by
    intro i j z
    have e := t i
    rw [z] at e
    exact x i j (e.symm.trans (t j))
  exact Fintype.card_le_of_injective r inj

theorem multiplicity_exact (p : ∀ i, JointOptimal (F i) k)
    (x : ∀ i j, Congruent (F i) (F j) → i=j)
    (q : ∀ A, JointOptimal A k → frequency A=f → ∃ i, Congruent (F i) A)
    (v : ∀ i, frequency (F i)=f) : jointMultiplicity k f=Fintype.card α := by
  let H := (jointN_complete k).choose
  have u : Represents (fun A => JointOptimal A k) H := (jointN_complete k).choose_spec
  let Z := {i : Fin (jointN k) // frequency (H i)=f}
  let G : Z → Finset Pt := fun i => H i.val
  have w (i : Z) : JointOptimal (G i) k := u.1 i
  have y (i j : Z) (e : Congruent (G i) (G j)) : i=j :=
    Subtype.ext (((u.2 _).mp (u.1 j)).unique e (Congruent.refl _))
  refine le_antisymm (multiplicity_bound w y q fun i => i.property)
    (multiplicity_bound (G:=G) p x ?_ v)
  intro A a e
  obtain ⟨i,t,_⟩ := (u.2 A).mp a
  exact ⟨⟨i,(funext t.frequencies).symm.trans e⟩,t⟩

theorem multiplicity_any (p : Represents (fun A => JointOptimal A k) F) (f : ℕ → ℕ) :
    jointMultiplicity k f=Fintype.card {i // frequency (F i)=f} := by
  let Z := {i // frequency (F i)=f}
  refine multiplicity_exact (F:=fun i : Z => F i) (fun _ => p.1 _) ?_ ?_ fun i => i.property
  · intro i j e
    exact Subtype.ext (((p.2 _).mp (p.1 j)).unique e (Congruent.refl _))
  intro A a e
  obtain ⟨i,t,_⟩ := (p.2 A).mp a
  exact ⟨⟨i,(funext t.frequencies).symm.trans e⟩,t⟩

end

theorem IdentifiesList.count_band (h : IdentifiesList S v k) (d : v.Nodup) (n : v.length=m)
    (e : ∀ A, Within S A ↔ JointOptimal A k ∧ frequency A=f) : jointMultiplicity k f=m := by
  rw [← n,← h.size,← Fintype.card_fin S.length]
  let F := fun i => (S.get i).toFinset
  have o (i) := (e _).mp (show Within S (F i) from ⟨S.get i,List.get_mem _ i,Congruent.refl _⟩)
  refine multiplicity_exact (fun i => (o i).1) ?_ ?_ (fun i => (o i).2)
  · intro i j w
    have q : localKey (S.get i)=localKey (S.get j) := by
      rw [local_exact (h.valid _ (List.get_mem _ i)).2,local_exact (h.valid _ (List.get_mem _ j)).2]
      exact w.angular
    have nd : (S.map localKey).Nodup := h.key.symm ▸ d
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using q
  intro A a t
  obtain ⟨B,m,y⟩ := (e A).mpr ⟨a,t⟩
  obtain ⟨i,rfl⟩ := List.get_of_mem m
  exact ⟨i,y⟩

end Hex.Honey.Grow
