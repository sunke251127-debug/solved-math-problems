import CutInjection

/-! A terminal seen by any nonempty patch has a strict bias.
Flipping just that terminal cannot produce the constant inactive
state. Otherwise its whole incident face would belong to the terminal. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
variable (D : World) {i : D.Area} {t : D.Gate}
variable {S : Finset D.Area} {f : D.Block → Bool}
set_option maxHeartbeats 1200000

private theorem around_six (P : I → Prop) (h : ∀ x, P x → P (x-1)) (x : I) (a : P x) :
    ∀ y, P y := by
  have all : ∀ x y : I, y=x ∨ y=x-1 ∨ y=x-1-1 ∨ y=x-1-1-1 ∨
      y=x-1-1-1-1 ∨ y=x-1-1-1-1-1 := by decide +kernel
  intro y
  rcases all x y with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact h _ a
  · exact h _ (h _ a)
  · exact h _ (h _ (h _ a))
  · exact h _ (h _ (h _ (h _ a)))
  exact h _ (h _ (h _ (h _ (h _ a))))

theorem terminal_touch (w : t.val ∈ D.sites i) :
    ∃ b ∈ D.sites i, b≠t.val ∧ (D.le t.val b ∨ D.le b t.val) := by
  obtain ⟨v,m,h⟩ := D.atSite.mp w
  obtain ⟨p,n,g⟩ := mem_verts.mp m
  obtain ⟨x,rfl⟩ := mem_corners.mp g
  by_contra q
  have same (a b : D.Block) (u : a ∈ D.sites i) (c : b ∈ D.sites i) (l : D.le a b) :
      a=t.val ↔ b=t.val := by
    constructor
    · rintro rfl
      exact by_contra fun z => q ⟨b,c,z,.inl l⟩
    rintro rfl
    exact by_contra fun z => q ⟨a,u,z,.inr l⟩
  have step (j) : D.lab (corner p j)=t.val → D.lab (corner p (j-1))=t.val := by
    have a := edges_ends (has_edge n j)
    have z := same _ _ (D.atVertex a.1) (D.atVertex a.2) (D.order_edge (has_edge (D.area_sub i n) j))
    rcases side_ends p j with r|r <;> rw [r.1,r.2] at z
    · exact z.mp
    exact z.mpr
  apply disjoint_left.mp (D.diff i t) n
  refine D.inRoom.mpr ⟨D.area_sub i n,?_⟩
  intro v y
  obtain ⟨k,rfl⟩ := mem_corners.mp y
  exact D.labelled.mpr ⟨has_vertex (D.area_sub i n) _,around_six _ step x h k⟩

theorem active_obstruction (w : t.val ∈ D.scope S) (m : f ∈ D.statesAt S t true) :
    ∃ b ∈ D.scope S, b≠t.val ∧ f b=D.hue t.val := by
  obtain ⟨i,n,a⟩ := D.in_scope.mp w
  obtain ⟨b,u,v,d⟩ := D.terminal_touch a
  have c := D.when_active.mp (mem_filter.mp m).2
  unfold lit at c
  have l := (D.in_forms.mp (mem_filter.mp m).1).1 i n
  refine ⟨b,D.in_scope.mpr ⟨i,n,u⟩,v,?_⟩
  cases e : D.hue t.val
  · have z := d.resolve_left (fun o => v (D.hue_false (D.gate t) e _ o))
    cases h : f b
    · rfl
    exact Bool.false_ne_true ((c.trans e).symm.trans (l _ u _ a z h)) |>.elim
  have z := d.resolve_right (fun o => v ((D.hue_true _).mp e _ o))
  exact l _ a _ u z (c.trans e)

end Hex.Honey.World
