import CycleCount
import Colour

namespace Hex.Net
open Finset
open scoped Classical
variable {α β : Type} [DecidableEq α]
variable {G : Net α β} {S : Finset α} {E : Finset β} {x y : α}

def Travels (G : Net α β) (e : β) (u v : α) :=
  (G.left e=u ∧ G.right e=v) ∨ (G.right e=u ∧ G.left e=v)

inductive Route (G : Net α β) (E : Finset β) (x : α) : α → ℕ → Prop
  | base : Route G E x x 0
  | hop {e u v k} : Route G E x u k → e ∈ E → G.Travels e u v → Route G E x v (k+1)

noncomputable def level (G : Net α β) (E : Finset β) (x y : α) :=
  if h : ∃ n, G.Route E x y n then Nat.find h else 0

omit [DecidableEq α] in
theorem reachable (h : G.Connects S E) (m : x ∈ S) (n : y ∈ S) :
    ∃ i, G.Route E x y i := by
  apply h (fun t => ∃ i, G.Route E x t i) _ _ m ⟨0,.base⟩ _ n
  intro e u
  exact ⟨fun ⟨_,a⟩ => ⟨_,.hop a u (.inl ⟨rfl,rfl⟩)⟩,
    fun ⟨_,a⟩ => ⟨_,.hop a u (.inr ⟨rfl,rfl⟩)⟩⟩

omit [DecidableEq α] in
theorem predecessor (h : G.Connects S E) (m : x ∈ S) (n : y ∈ S) (a : y ≠ x) :
    ∃ e ∈ E, ∃ u, G.Travels e y u ∧ G.level E x u < G.level E x y := by
  have z := reachable h m n
  have t : G.Route E x y (G.level E x y) := by
    rw [level,dif_pos z]
    exact Nat.find_spec z
  generalize eq : G.level E x y=k at t
  cases t with
  | base => exact (a rfl).elim
  | @hop e u v k r g i =>
    refine ⟨_,g,u,?_,?_⟩
    · exact i.elim (fun p => .inr p.symm) fun p => .inl p.symm
    have b : ∃ i, G.Route E x u i := ⟨k,r⟩
    rw [level,dif_pos b]
    exact Nat.lt_succ_of_le (Nat.find_min' b r)

theorem root_exists (h : G.Connects S E) (m : x ∈ S) (a : E.card+1=S.card) :
    ∃ T : Rooted α, ∀ e ∈ E, T.parent (G.left e)=G.right e ∨ T.parent (G.right e)=G.left e := by
  have z (v) (hv : v ∈ S.erase x) := predecessor h m (mem_erase.mp hv).2 (mem_erase.mp hv).1
  choose f hf p hp using z
  have inj : ∀ u (hu : u ∈ S.erase x) v (hv : v ∈ S.erase x), f u hu=f v hv → u=v := by
    intro u hu v hv eq
    obtain ⟨g,k⟩ := hp u hu
    obtain ⟨j,l⟩ := hp v hv
    rw [eq] at g
    unfold Travels at g j
    grind
  have eq : (S.erase x).attach.image (fun v => f v.val v.property) = E := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨v,_,rfl⟩ := mem_image.mp he
      exact hf _ _
    · rw [card_image_of_injective _ (by
        intro u v t
        exact Subtype.ext (inj _ _ _ _ t)),card_attach,card_erase_of_mem m]
      omega
  let T : Rooted α := {
    parent := fun v => if hv : v ∈ S.erase x then p v hv else v
    height := G.level E x
    descent := by
      intro v
      dsimp
      split
      next t => exact fun _ => (hp v t).2
      next => exact fun h => (h rfl).elim
  }
  refine ⟨T,?_⟩
  intro e he
  rw [← eq] at he
  obtain ⟨v,_,rfl⟩ := mem_image.mp he
  have g : T.parent v.val=p _ v.property := dif_pos v.property
  rcases (hp v.val v.property).1 with ⟨u,w⟩|⟨u,w⟩
  · exact .inl (by rw [u,w,g])
  · exact .inr (by rw [u,w,g])
end Hex.Net
