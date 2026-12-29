import RootTree

/-! An endomorphism of a finite tree with no fixed edge has at
most one fixed vertex. No ordering of neighbours is required. -/
namespace Hex.Net
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : Type} [DecidableEq α] {G : Net α β} {S : Finset α}
    {E : Finset β} {x y : α}

omit [DecidableEq α] in
theorem level_map {f : α → α} {g : β → β}
    (u : f x=x) (w : ∀ e ∈ E, g e ∈ E ∧ G.left (g e)=f (G.left e) ∧
      G.right (g e)=f (G.right e))
    (b : ∃ n, G.Route E x y n) : G.level E x (f y) ≤ G.level E x y := by
  have step {t n} (l : G.Route E x t n) : G.Route E x (f t) n := by
    induction l with
    | base => rw [u]; exact .base
    | @hop e i j k _ m d ih =>
      obtain ⟨a,c,h⟩ := w e m
      refine .hop ih a ?_
      unfold Travels at d ⊢
      rw [c,h]
      rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
  have r := step (Nat.find_spec b)
  have z : ∃ n, G.Route E x (f y) n := ⟨_,r⟩
  rw [level,dif_pos z,level,dif_pos b]
  exact Nat.find_min' z r

theorem tree_fixed_unique (h : G.Connects S E) (a : E.card+1=S.card)
    (m : x ∈ S) (n : y ∈ S) {f : α → α} {g : β → β}
    (u : f x=x) (v : f y=y)
    (w : ∀ e ∈ E, g e ∈ E ∧ G.left (g e)=f (G.left e) ∧
      G.right (g e)=f (G.right e))
    (d : ∀ e ∈ E, g e≠e) (full : ∀ i, i ∈ S) : y=x := by
  by_contra ne
  have z (j) (hj : j ∈ S.erase x) := predecessor h m (mem_erase.mp hj).2 (mem_erase.mp hj).1
  choose l hl p hp using z
  have unique {i j e r t} (hi : G.Travels e i r) (hj : G.Travels e j t)
      (bi : G.level E x r < G.level E x i) (bj : G.level E x t < G.level E x j) : i=j := by
    unfold Travels at hi hj
    grind
  have inj : ∀ i (hi : i ∈ S.erase x) j (hj : j ∈ S.erase x), l i hi=l j hj → i=j := by
    intro i hi j hj eq
    obtain ⟨b,c⟩ := hp i hi
    rw [eq] at b
    exact unique b (hp j hj).1 c (hp j hj).2
  have eq : (S.erase x).attach.image (fun j => l j.val j.property) = E := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact hl _ _
    · rw [card_image_of_injective _ (by
        intro i j t
        exact Subtype.ext (inj _ _ _ _ t)),card_attach,card_erase_of_mem m]
      omega
  have b : y ∈ S.erase x := mem_erase.mpr ⟨ne,n⟩
  obtain ⟨c,r⟩ := hp y b
  obtain ⟨k,q,s⟩ := w _ (hl y b)
  have move : G.Travels (g (l y b)) y (f (p y b)) := by
    unfold Travels at c ⊢
    rw [q,s]
    rcases c with ⟨i,j⟩ | ⟨i,j⟩
    · exact .inl ⟨by rw [i,v],by rw [j]⟩
    exact .inr ⟨by rw [i,v],by rw [j]⟩
  have bound := lt_of_le_of_lt (level_map u w (reachable h m (full (p y b)))) r
  rw [← eq] at k
  obtain ⟨⟨i,t⟩,_,e⟩ := mem_image.mp k
  change l i t=g (l y b) at e
  rw [← e] at move
  obtain rfl := unique (hp i t).1 move (hp i t).2 bound
  exact d _ (hl _ t) e.symm

end Hex.Net
