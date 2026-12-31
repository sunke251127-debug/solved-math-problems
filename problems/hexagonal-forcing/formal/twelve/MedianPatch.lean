import Pendant
import WindowClip

/-! A connected piece outside a balanced clip fits on one side. There is a connected majority separated from the piece by at least one layer of cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {c : Bool} {F : Chart c}


def Buffered (A B : Finset Pt) : Prop :=
  ∀ U, U ⊆ A → U.Nonempty → Meets U → Disjoint U B →
    2*U.card<A.card ∧ ∃ V, V ⊆ A ∧ Meets V ∧ A.card<2*V.card ∧ Apart U V

theorem Buffered.map (w : Buffered A B) (F : Chart c) : Buffered (A.image F.f) (B.image F.f) := by
  intro U h s l d
  have a := image_mono F.inverse.f h
  rw [F.unimage] at a
  have b : Disjoint (U.image F.inverse.f) B := by
    refine disjoint_left.mpr ?_
    intro p v r
    obtain ⟨x,i,rfl⟩ := mem_image.mp v
    exact disjoint_left.mp d i (mem_image.mpr ⟨_,r,F.redo _⟩)
  obtain ⟨e,V,i,t,r,z⟩ := w _ a (s.image _) (Pendants.image_connected _ l) b
  rw [card_image_of_injective _ F.inverse.inj] at e
  rw [card_image_of_injective _ F.inj]
  refine ⟨e,_,image_mono F.f i,Pendants.image_connected _ t,?_,?_⟩
  · rwa [card_image_of_injective _ F.inj]
  intro x m y n u
  obtain ⟨y,j,rfl⟩ := mem_image.mp n
  apply z _ (mem_image_of_mem F.inverse.f m) _ j
  rcases u with rfl|u
  · exact .inl (F.undo y)
  exact .inr (by simpa only [F.undo] using F.inverse.adj u)

theorem buffered_of_sides
    (t : ∀ p ∈ A, p ∉ B → ∃ X V : Finset Pt, p ∈ X ∧
      (∀ x ∈ X, ∀ y ∈ A, Adj x y → y ∉ B → y ∈ X) ∧
      2*X.card<A.card ∧ V ⊆ A ∧ Meets V ∧ A.card<2*V.card ∧ Apart X V) :
    Buffered A B := by
  rintro U h ⟨p,i⟩ l d
  obtain ⟨X,V,v,m,e,s,a,b,z⟩ := t p (h i) (disjoint_left.mp d i)
  have u : U ⊆ X := by
    intro y j
    exact l (· ∈ X) (fun x _ r g f k => m x k _ (h g) f (disjoint_left.mp d g)) _ i v _ j
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left 2 (card_le_card u)) e,V,s,a,b,
    fun _ j => z _ (u j)⟩

end Hex.Honey
