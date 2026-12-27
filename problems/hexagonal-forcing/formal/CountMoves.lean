import MoveUnion

/-! Disjoint accounting at an articulation. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b x : D.Block} {S T : Finset D.Area}

variable (m : i ∈ S) (w : D.ties S i={t}) (r : s ∈ D.forms (S.erase i))
    (a : g ∈ D.rows i) (e : g t.val=s t.val)

theorem move_scope (h : b ∈ D.movable S s) : b ∈ D.scope S := (D.can_move.mp h).1

theorem move_sites (h : b ∈ D.movable {i} s) : b ∈ D.sites i := by
  simpa [scope] using D.move_scope h

include w in
theorem leaf_private (n : b ≠ t.val) (y : b ∈ D.sites i) : b ∉ D.scope (S.erase i) := by
  intro g
  exact n (mem_singleton.mp (D.leaf_scope w ▸ mem_inter.mpr ⟨y,g⟩))

include m w r a e in
theorem move_erase :
    (D.movable S (D.uniteRow i (s,g))).erase t.val =
      ((D.movable {i} g).erase t.val) ∪ ((D.movable (S.erase i) s).erase t.val) := by
  ext b
  rw [mem_union,mem_erase,mem_erase,mem_erase,D.move_union m w r a e]
  constructor
  · rintro ⟨n,h|h,z,v⟩
    · exact .inl ⟨n,z h⟩
    exact .inr ⟨n,v h⟩
  rintro (⟨n,h⟩|⟨n,h⟩)
  · have m' := D.move_sites h
    exact ⟨n,Or.inl m',fun _ => h,fun l => (D.leaf_private w n m' l).elim⟩
  have m' := D.move_scope h
  exact ⟨n,Or.inr m',fun l => (D.leaf_private w n l m').elim,fun _ => h⟩

include m w r a e in
theorem move_join :
    t.val ∈ D.movable S (D.uniteRow i (s,g)) ↔
      t.val ∈ D.movable {i} g ∧ t.val ∈ D.movable (S.erase i) s := by
  have b : t.val ∈ D.sites i ∩ D.scope (S.erase i) := by rw [D.leaf_scope w];simp
  obtain ⟨l,h⟩ := mem_inter.mp b
  rw [D.move_union m w r a e,and_iff_right (.inl l),imp_iff_right l,imp_iff_right h]

include m w r a e in
theorem move_left (h : b ∈ D.sites i) (n : b ≠ t.val) :
    b ∈ D.movable S (D.uniteRow i (s,g)) ↔ b ∈ D.movable {i} g := by
  rw [D.move_union m w r a e]
  exact ⟨fun l => l.2.1 h,fun l => ⟨.inl h,fun _ => l,
    fun v => (D.leaf_private w n h v).elim⟩⟩

include m w r a e in
theorem moves_count :
    (D.movable S (D.uniteRow i (s,g))).card=
      ((D.movable {i} g).erase t.val).card+((D.movable (S.erase i) s).erase t.val).card+
        if t.val ∈ D.movable {i} g ∧ t.val ∈ D.movable (S.erase i) s then 1 else 0 := by
  have d : Disjoint ((D.movable {i} g).erase t.val)
      ((D.movable (S.erase i) s).erase t.val) := by
    refine disjoint_left.mpr ?_
    intro b h j
    exact D.leaf_private w (mem_erase.mp h).1 (D.move_sites (mem_erase.mp h).2)
      (D.move_scope (mem_erase.mp j).2)
  rw [← card_union_of_disjoint d,← D.move_erase m w r a e]
  split
  · exact (card_erase_add_one ((D.move_join m w r a e).mpr ‹_›)).symm
  rw [erase_eq_of_notMem ((D.move_join m w r a e).not.mpr ‹_›),add_zero]

end Hex.Honey.World
