import TideCycle

/-! For all half-increments at least sixteen, the fifteen modes fall into two disjoint intervals of residues. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}

variable {a b c t : ℤ}

def mark (m : Mode) : ℤ × ℤ := (origin (1,1,-4) m,(base m).2.2%2)

def marks := modes.map mark

def place (t : ℤ) (z : ℤ × ℤ) := z.1+z.2*t

theorem marked : marks.Nodup ∧ ∀ z ∈ marks,
    (z.2=0 ∧ 2≤z.1 ∧ z.1≤14) ∨ (z.2=1 ∧ -1≤z.1 ∧ z.1≤9) := by
  decide +kernel

theorem place_bounds (u : 16≤t) {z : ℤ × ℤ} (e : z ∈ marks) :
    0≤place t z ∧ place t z<2*t := by
  unfold place
  rcases marked.2 _ e with h|h <;> rw [h.1] <;> omega

theorem place_unique (u : 16≤t) {x z : ℤ × ℤ} (a : x ∈ marks)
    (b : z ∈ marks) (h : place t x=place t z) : x=z := by
  unfold place at h
  rcases marked.2 _ a with f|f <;> rcases marked.2 _ b with g|g <;>
    rw [f.1,g.1] at h <;> exact Prod.ext (by omega) (by omega)

theorem place_eq (u : 16≤t) {m : Mode} (a : m ∈ modes) :
    symbol (1,1,t-4) m=place t (mark m) := by
  have q := place_bounds u (show mark m ∈ marks from List.mem_map_of_mem a)
  have y : pitch (1,1,t-4)=2*t := by simp only [pitch,dot]; omega
  have e : origin (1,1,t-4) m=place t (mark m)+(base m).2.2/2*(2*t) := by
    simp only [place,mark,origin,dot,Int.emod_def]
    ring
  rw [symbol,y,e,Int.add_mul_emod_self_right,Int.emod_eq_of_lt q.1 q.2]

theorem long_step (u : 16≤t) : Separates (1,1,t-4) := by
  apply sound
  have y : pitch (1,1,t-4)=2*t := by simp only [pitch,dot]; omega
  refine ⟨by omega,?_⟩
  have eq : modes.map (symbol (1,1,t-4))=marks.map (place t) := by
    rw [marks,List.map_map]
    apply List.map_congr_left
    intro m h
    exact place_eq u h
  rw [eq]
  exact List.Nodup.map_on (fun _ f _ g => place_unique u f g) marked.1

end Shores.Grading

end Hex.Honey
