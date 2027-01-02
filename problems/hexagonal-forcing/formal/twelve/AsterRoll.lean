import SummitMore

/-! Add exact counts for any further subset of the 24 rows. For every row outside the subset use a realized shape. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

def row (i : Fin 24) := OfTree (absentIndex i+1)

def Part (S : Finset (Fin 24)) (A : Finset Pt) := ∃ i ∈ S, row i A

theorem belongs (h : row i A) : OtherTrees A := by
  obtain ⟨_,p,q,t⟩ := absent_test.1 i
  refine ⟨h.1,?_⟩
  rintro (x|x|x)
  · exact p ((minimal_length h).mp x)
  · exact disjoint_trees q h x
  exact disjoint_trees t h x

theorem separate (x : row i A) (y : row j B) (z : Congruent A B) : i=j :=
  absent_test.2 i j (unique_frame x y z)

theorem stable : Stable (Part S) := by
  rintro X Y e ⟨i,z,h⟩
  exact ⟨i,z,stable_tree e h⟩

theorem other (h : Part S A) : OtherTrees A := by
  obtain ⟨_,_,g⟩ := h
  exact belongs g

theorem single (x : CountsClasses (row i) n) : CountsClasses (Part {i}) n := by
  apply x.rewrite
  intro A
  simp [Part]

theorem plus (x : CountsClasses (row i) n) (y : CountsClasses (Part S) m) (v : i ∉ S) :
    CountsClasses (Part (insert i S)) (n+m) := by
  have g : ∀ A, row i A → Part S A → False := by
    rintro A w ⟨j,h,z⟩
    exact v ((separate w z (Congruent.refl _)).symm ▸ h)
  apply (unite x y g).rewrite
  intro A
  simp only [Part,mem_insert]
  constructor
  · rintro (p|⟨j,h,q⟩)
    · exact ⟨i,.inl rfl,p⟩
    exact ⟨j,.inr h,q⟩
  rintro ⟨j,rfl|h,q⟩
  · exact .inl q
  exact .inr ⟨j,h,q⟩

def Tail (S : Finset (Fin 24)) (A : Finset Pt) := OtherTrees A ∧ ¬Part S A

theorem tail_stable : Stable (Tail S) :=
  fun e v => ⟨plain_remainder.1 e v.1,fun z => v.2 (stable e.symm z)⟩

theorem tail_lower (h : CountsClasses (Tail S) m) : 24 ≤ m+S.card := by
  obtain ⟨f,_,v⟩ := h
  choose g b z using absent_witness
  have r (i : ↥(Sᶜ : Finset (Fin 24))) : Tail S (g i) := by
    refine ⟨b _,?_⟩
    rintro ⟨j,h,x⟩
    have e := separate (i:=i.val) (z i) x (Congruent.refl _)
    exact (mem_compl.mp i.property) (e.symm ▸ h)
  choose x y using fun i => ((v _).mp (r i)).exists
  have k : Function.Injective x := by
    intro i j e
    have w := y i
    rw [e] at w
    exact Subtype.ext (separate (z i) (z j) (w.symm.trans (y j)))
  have s := Fintype.card_le_of_injective x k
  rw [Fintype.card_coe,card_compl,Fintype.card_fin,Fintype.card_fin] at s
  omega

theorem split (a : CountsClasses EightTrees 252025) (h : CountsClasses (Part S) n) :
    252049+n ≤ Grow.N 10+S.card ∧
    CountsClasses (Tail S) (Grow.N 10-(252025+n)) := by
  obtain ⟨b,v⟩ := rest_counts a
  obtain ⟨m,t⟩ := subcount v (tail_stable (S:=S)) (fun _ x => x.1)
  have r : ∀ A, Part S A ∨ Tail S A ↔ OtherTrees A := by
    intro A
    exact ⟨fun z => z.elim other (fun x => x.1),fun x =>
      or_iff_not_imp_left.mpr fun y => ⟨x,y⟩⟩
  have e := v.unique ((unite h t (fun _ y z => z.2 y)).rewrite r)
  have u := tail_lower t
  rw [show Grow.N 10-(252025+n)=m by omega]
  exact ⟨by omega,t⟩

def Combined (S : Finset (Fin 24)) (A : Finset Pt) := EightTrees A ∨ Part S A

theorem combine (x : CountsClasses (Part S) n)
    (a : CountsClasses EightTrees 252025)
    (b : CountsClasses (fun A => EightTrees A ∧ Asymmetric A) 250513)
    (c : DirectCount EightTrees 503526) :
    CountsClasses (Combined S) (252025+n) ∧
    CountsClasses (fun A => Combined S A ∧ Asymmetric A) (250513+n) ∧
    DirectCount (Combined S) (503526+2*n) := by
  have g : ∀ A, EightTrees A → Part S A → False := fun _ h p => (other p).2 h
  have y : ∀ A, Part S A → Asymmetric A := fun _ p => plain_remainder.2 _ (other p)
  refine ⟨unite a x g,?_,direct_union c
    (x.doubled stable (fun _ p => (y _ p).no_flip)) eight_stable stable g⟩
  apply (unite b x (fun _ v z => g _ v.1 z)).rewrite
  intro A
  rw [Combined,or_and_right]
  exact or_congr Iff.rfl (and_iff_left_of_imp (y A)).symm

end Completion

end Hex.Honey.Grow.Saddle.Gauge
