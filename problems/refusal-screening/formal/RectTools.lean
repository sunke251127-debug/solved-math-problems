import RectUpper
import RectLower
import Mathlib.Data.Finset.Lattice.Fold
namespace Screening.Rect
open scoped Classical

variable {a p q b i j h t c x : ℕ} {L G Q R S : F} {A B : Test} {P : Zone}

theorem fresh (L : F) : ∃ x : ℕ, x ∉ L := by
  refine ⟨L.sup id+1,?_⟩
  intro w
  have z : L.sup id + 1 ≤ L.sup id := Finset.le_sup (f:=id) w
  omega

theorem choose (L : F) (h : ℕ) : ∃ G : F, Disjoint G L ∧ G.card=h := by
  induction h with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ h ih =>
    obtain ⟨G,d,c⟩ := ih
    obtain ⟨x,n⟩ := fresh (G ∪ L)
    have e := (Finset.notMem_union.mp n).1
    refine ⟨insert x G,?_,by rw [Finset.card_insert_of_notMem e,c]⟩
    rw [Finset.disjoint_left] at d ⊢
    grind

theorem Seq.change (u : Seq a i L A) (sub : L ⊆ G) (m : ∀ P R, A P R → B P R) :
    Seq a i G B := by
  induction a generalizing L G A B i with
  | zero => exact u.imp_right (m _ _)
  | succ a ih =>
    rcases u with hi|w|⟨x,hx,y,n⟩
    · exact Or.inl hi
    · exact Or.inr (Or.inl (m _ _ w))
    · refine Or.inr (Or.inr ⟨x,sub hx,ih y (by grind) ?_,ih n (by grind) ?_⟩)
      · exact fun _ _ => m _ _
      · exact fun _ _ => m _ _

theorem seqBase (L : F) : Seq L.card 1 L (fun P _ => L ⊆ P) := by
  induction L using Finset.induction_on with
  | empty => exact Or.inr (by simp)
  | @insert x L hx ih =>
    rw [Finset.card_insert_of_notMem hx]
    refine Or.inr (Or.inr ⟨x,by simp,ih.change (by grind) ?_,?_⟩)
    · intro P N w; simp [pay,w]
    · cases L.card <;> exact Or.inl rfl

theorem symmetricHeavy (sym : ∀ i h, P i h ↔ P h i) (i h : ℕ) :
    heavy P i h = heavy P h i := by
  induction i generalizing h with
  | zero => cases h <;> simp [heavy]
  | succ i hi =>
    induction h with
    | zero => simp [heavy]
    | succ h hh =>
      conv_lhs => rw [heavy]
      conv_rhs => rw [heavy]
      rw [hi (h+1),hh,sym (i+1) (h+1)]
      omega

theorem symmetricRec (p b i h : ℕ) : Rec p b i h ↔ Rec p b h i := by
  induction p generalizing b i h with
  | zero => exact or_comm
  | succ p ih =>
    simp only [Rec]
    exact exists_congr fun q => by rw [symmetricHeavy (ih q) i h]

theorem depth (r : Rec p b i h) (ip : 1≤i) (hp : 1≤h) : i+h-1 ≤ b := by
  induction p generalizing b i h with
  | zero => rcases r with a|a <;> omega
  | succ p ih =>
    obtain ⟨q,w⟩ := r
    have chain : ∀ j t, 1≤j → 1≤t → j+t-1 ≤ heavy (Rec p q) j t + q := by
      intro j
      induction j with
      | zero => intro t x; omega
      | succ j hi =>
        intro t
        induction t with
        | zero => intro x y; omega
        | succ t ht =>
          intro pj pt
          rw [heavy]
          split
          · rename_i z
            have := ih z pj pt; omega
          · by_cases y : 1≤t
            · have := ht pj y; omega
            · by_cases x : 1≤j
              · have := hi (t+1) x pt; omega
              · omega
    exact le_trans (chain _ _ ip hp) w


end Screening.Rect
