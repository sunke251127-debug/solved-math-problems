import WorldGuard
import Runs

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {b : D.Block} {A : Finset Pt} {p : Pt} {i : I}

theorem on_side (m : p ∈ D.A) (b : D.Block) (i : I) :
    side p i ∈ D.inside b ↔ corner p i ∈ b.val ∧ corner p (i-1) ∈ b.val := by
  rw [D.inInside,and_iff_right (has_edge m i),D.labelled,D.labelled,
    and_iff_right (has_vertex m i),and_iff_right (has_vertex m (i-1))]
  rcases side_ends p i with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c]
  exact and_comm

theorem beside (t : D.Ends b) (m : p ∈ D.A) (n : p ∉ D.room b) (i : I) :
    p+dir i ∈ D.room b ↔ corner p i ∈ b.val ∧ corner p (i-1) ∈ b.val := by
  rw [← D.on_side m b i,← D.end_edges t,mem_side_edges,or_iff_right n]

theorem corner_lab (t : D.Ends b) (n : p ∉ D.room b) (i : I) :
    corner p i ∈ b.val ↔ p+dir i ∈ D.room b ∨ p+dir (i+1) ∈ D.room b := by
  rw [← D.end_verts t,corner_verts,or_iff_right n]

theorem run_hue (t : D.Ends b) (m : p ∈ D.A) (n : p ∉ D.room b) (i : I)
    (x : ringBits (D.room b) p i ≠ ringBits (D.room b) p (i+1)) : tint i=D.hue b := by
  apply D.guarded t (singleton_subset_iff.mpr m) (disjoint_singleton_right.mpr n) (corner p i)
    _ (by rw [verts_one];exact has_corner ..)
  rw [in_apex,star_out n]
  unfold ringBits at x
  by_cases a : p+dir i ∈ D.room b <;> by_cases e : p+dir (i+1) ∈ D.room b <;>
    simp [a,e] at x ⊢

theorem runs_cell (t : D.Ends b) (m : p ∈ D.A) (n : p ∉ D.room b) :
    runs (ringBits (D.room b) p) (D.hue b) := by
  refine ⟨?_,?_,D.run_hue t m n⟩
  · by_contra! k
    refine n (D.inRoom.mpr ⟨m,?_⟩)
    intro v a
    obtain ⟨i,rfl⟩ := mem_corners.mp a
    have x : ringBits (D.room b) p i=true := by
      have := k i
      cases q : ringBits (D.room b) p i <;> simp_all
    exact ((D.beside t m n i).mp ((true_bits ..).mp x)).1
  · intro i a h
    rw [true_bits,D.beside t m n]
    exact ⟨(D.corner_lab t n _).mpr (.inr ((true_bits ..).mp h)),
      (D.corner_lab t n _).mpr (.inl ((true_bits ..).mp a))⟩

theorem end_runs (t : D.Ends b) (s : A ⊆ D.A) (d : Disjoint A (D.room b)) :
    RunsOn A (D.room b) (D.hue b) :=
  ⟨d,fun _ m => D.runs_cell t (s m) (disjoint_left.mp d m)⟩
end Hex.Honey.World
