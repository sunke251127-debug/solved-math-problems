import RectPlay
import RectRec

namespace Screening.Rect
open scoped Classical

/-! Sequential play with at most a singleton purchases, and rank i (strictly
fewer than i failures), where rank zero has no legal input. -/
def Seq : ℕ → ℕ → F → Test → Prop
  | 0,i,_,A => i=0 ∨ A ∅ ∅
  | a+1,i,L,A => i=0 ∨ A ∅ ∅ ∨ ∃ x ∈ L,
      Seq a i (L.erase x) (pay A {x} ∅) ∧ Seq a (i-1) (L.erase x) (pay A {x} {x})

variable {a p b i j h q x : ℕ} {L G Q R S : F} {A B : Test}
theorem short (ok : Law A) (u : Seq a i L A) (r : a < i) : A ∅ ∅ := by
  induction a generalizing i L A with
  | zero => exact u.resolve_left (by omega)
  | succ a ih =>
    rcases u with hx|d|⟨x,_,y,n⟩
    · omega
    · exact d
    · have l := ih (ok.paid _ _) y (by omega)
      have g := ih (ok.paid _ _) n (by omega)
      apply ok.drop _ _ x
      · simpa [pay] using l
      · simpa [pay] using g

theorem done (d : A ∅ ∅) (p b i : ℕ) (L : F) : Play p b i L A := by
  induction p generalizing A b i L with
  | zero => exact d
  | succ p ih =>
    refine ⟨∅,by simp,0,by simp,?_⟩
    intro R r _
    have u : R=∅ := by simpa using r
    subst R
    exact ih (by simpa [pay] using d) _ _ _

/-- Paying for a superset of the simulated first batch. -/
theorem extra (ok : Law A) (s : S ⊆ Q) (r : R ⊆ Q)
    (u : Q ⊆ L) (g : R.card < i)
    (w : Play p q (i-(R ∩ S).card) (L \ S) (pay A S (R ∩ S))) :
    Play p q (i-R.card) (L \ Q) (pay A Q R) := by
  have eq : (R \ S).card + (R ∩ S).card = R.card := by
    rw [← Finset.card_union_of_disjoint (show Disjoint (R \ S) (R ∩ S) by
      rw [Finset.disjoint_left]; grind),Finset.sdiff_union_inter]
  refine project (S:=R \ S) w (by grind) (by grind) (by omega) ?_
  intro P N pl nl pd nd z
  rw [Finset.disjoint_left] at pd
  unfold pay at *
  exact ok.mono (by grind) (by grind) z

def Front (p q i : ℕ) (L : F) (A : Test) (S : F) :=
  S ⊆ L ∧ ∀ R ⊆ S, R.card < i →
     Play p q (i-R.card) (L \ S) (pay A S R)

theorem combineFront (ok : Law A) (hx : x ∈ L)
    (y : Front p q (i+1) (L.erase x) (pay A {x} ∅) G)
    (z : Front p q i (L.erase x) (pay A {x} {x}) S) :
    Front p q (i+1) L A (insert x (G ∪ S)) := by
  obtain ⟨g,y⟩ := y
  obtain ⟨s,z⟩ := z
  have sub : insert x (G ∪ S) ⊆ L := by grind
  refine ⟨sub,?_⟩
  intro R r k
  by_cases isN : x ∈ R
  · apply extra (S:=insert x S) ok (by grind) r sub k
    have eq : R ∩ insert x S = insert x (R ∩ S) := by ext d; simp; grind
    have le := Finset.card_le_card (show R ∩ insert x S ⊆ R from Finset.inter_subset_left)
    have xn : x ∉ R ∩ S := by grind
    rw [eq,Finset.card_insert_of_notMem xn] at le ⊢
    have e : pay A (insert x S) (insert x (R ∩ S)) = pay (pay A {x} {x}) S (R ∩ S) := by
      funext P N; unfold pay; congr 1 <;> ext d <;> simp; grind
    rw [e,show i+1-((R ∩ S).card+1)=i-(R ∩ S).card by omega,
      show L \ insert x S = L.erase x \ S by ext d; simp; grind]
    exact z _ Finset.inter_subset_right (by omega)
  · apply extra (S:=insert x G) ok (by grind) r sub k
    have eq : R ∩ insert x G = R ∩ G := by ext d; simp; grind
    have le : (R ∩ G).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
    have e : pay A (insert x G) (R ∩ G) = pay (pay A {x} ∅) G (R ∩ G) := by
      funext P N; unfold pay; congr 1 <;> ext d <;> simp; grind
    rw [eq,e,show L \ insert x G = L.erase x \ G by ext d; simp; grind]
    exact y _ Finset.inter_subset_right (by omega)

end Screening.Rect
