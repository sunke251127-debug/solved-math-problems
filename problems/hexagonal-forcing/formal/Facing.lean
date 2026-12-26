import Accounting
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {b : D.Block} {c : Bool} {k : ℕ}

def view (c : Bool) : D.Block → D.Block → Prop := if c then D.le else Rev D.le
noncomputable abbrev starts (c : Bool) := minima (D.view c)
def Separated := Disjoint (D.starts true) (D.starts false)

theorem law_view (c) : OrderLaw (D.view c) := by
  cases c
  · exact D.law.dual
  · exact D.law
theorem flip_view (c) : D.view (!c) = Rev (D.view c) := by cases c <;> rfl
theorem via_view {u v} : D.view (!c) u v ↔ D.view c v u := by rw [D.flip_view c];rfl
theorem both (c) : D.starts c ∪ D.starts (!c) = D.tops := by
  ext x
  rw [mem_union,D.inTops,starts,starts,mem_minima,mem_minima]
  cases c
  · exact or_comm
  · exact Iff.rfl

theorem separated (n : 2 ≤ k) (lo : Lower (OrderStates D.le) k) : D.Separated := by
  rw [Separated,disjoint_left]
  intro b a z
  have f : First D.le b := mem_minima.mp a
  have g : First (Rev D.le) b := mem_minima.mp z
  have l (e) (m : e ∈ D.E) : net.left e ∈ b.val ↔ net.right e ∈ b.val :=
    ⟨D.lockL g m,D.lockR f m⟩
  have all (y : D.Block) : y=b := by
    have u := D.flat.linked.good.conn (fun v => v ∈ b.val) l
      _ (D.rep_active b) (D.rep_in b) _ (D.rep_active y)
    exact (D.rep_lab y).symm.trans (D.labelled.mp u).2
  have cap := card_le_card (show minima D.le ⊆ {b} from fun y _ => mem_singleton.mpr (all y))
  rw [card_singleton] at cap
  have := D.law.first_bound lo
  omega

theorem sep_view (h : D.Separated) (c) : Disjoint (D.starts c) (D.starts (!c)) := by
  cases c
  · exact h.symm
  · exact h
theorem not_both (h : D.Separated) (m : b ∈ D.starts c) : b ∉ D.starts (!c) :=
  disjoint_left.mp (D.sep_view h _) m
theorem in_gate (m : b ∈ D.starts c) : D.Ends b := by
  rw [← D.inTops,← D.both c]
  exact mem_union_left _ m

theorem side_eq (h : D.Separated) (m : D.Ends b) : b ∈ D.starts c ↔ D.hue b=c := by
  cases c
  · constructor
    · intro a
      exact Bool.eq_false_iff.mpr fun g => D.not_both h a (mem_minima.mpr ((D.hue_true b).mp g))
    · intro g
      exact mem_minima.mpr (D.hue_false m g)
  · exact mem_minima.trans (D.hue_true b).symm

theorem gate_card (h : D.Separated) (c) :
    Fintype.card D.Gate=(D.starts c).card+(D.starts (!c)).card := by
  rw [← card_union_of_disjoint (D.sep_view h c),D.both]
  exact Fintype.card_coe _

theorem gates_lower (n : 2 ≤ k) (lo : Lower (OrderStates D.le) k) :
    2*k ≤ Fintype.card D.Gate := by
  rw [D.gate_card (D.separated n lo) true]
  have x : k ≤ (D.starts true).card := D.law.first_bound lo
  have z : k ≤ (D.starts (!true)).card := D.law.dual.first_bound (lower_dual lo)
  omega

theorem area_non (n : 2 ≤ k) (lo : Lower (OrderStates D.le) k) : Nonempty D.Area := by
  by_contra a
  letI : IsEmpty D.Area := not_nonempty_iff.mp a
  have t := D.tree_count
  rw [show (univ : Finset D.Area)=∅ from univ_eq_empty, sum_empty,
    Fintype.card_eq_zero] at t
  have := D.gates_lower n lo
  omega

theorem lower_two (lo : Lower (OrderStates D.le) 2) : 13 ≤ D.A.card :=
  D.at_least_thirteen (D.gates_lower le_rfl lo)
end Hex.Honey.World
