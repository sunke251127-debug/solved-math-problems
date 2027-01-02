import TideDecode

/-! Exact image and the sharp onset of periodicity for the scalar statistic M + 5(E-G). -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxHeartbeats 4400000
def Taken (z : ℤ) :=
  ∃ (D : World) (k : ℕ), 3≤k ∧ Optimal D.A k ∧ points (1,1,6) D.A=z

def residues : List ℤ := [2,3,4,6,8,9,10,11,12,13,14,16,17,18,19]

theorem symbols :
    (∀ m ∈ modes, origin (1,1,6) m%20 ∈ residues) ∧
    (∀ r ∈ residues, ∃ m ∈ modes, origin (1,1,6) m%20=r ∧
      origin (1,1,6) m+(cutoff m:ℤ)*20≤63) := by
  decide +kernel

theorem taken_iff {z : ℤ} (h : 44≤z) : Taken z ↔ z%20 ∈ residues := by
  unfold Taken
  rw [image_exact]
  have w : pitch (1,1,6)=20 := by decide
  constructor
  · rintro ⟨m,g,n,_,rfl⟩
    rw [line,w,Int.add_mul_emod_self_right]
    exact symbols.1 _ g
  intro v
  obtain ⟨m,g,e,f⟩ := symbols.2 _ v
  refine ⟨m,g,((z-origin (1,1,6) m)/20).toNat,?_,?_⟩
  · omega
  rw [line,w]
  omega

theorem no_shift :
    ∀ j ∈ List.range 20,
      (∀ i ∈ List.range 20, (i:ℤ) ∈ residues ↔ ((i:ℤ)+j)%20 ∈ residues) → j=0 := by
  decide +kernel

theorem last_missing : ¬Taken 43 := score_impossible.mp (by decide +kernel)

theorem period_exact (b p : ℤ) (v : 0<p) :
    (∀ z : ℤ, b≤z → (Taken z ↔ Taken (z+p))) ↔ 44≤b ∧ p%20=0 := by
  constructor
  · intro g
    have r : (p%20).toNat ∈ List.range 20 := by rw [List.mem_range]; omega
    have d : p%20=0 := by
      suffices (p%20).toNat=0 by omega
      apply no_shift _ r
      intro i h
      rw [List.mem_range] at h
      let z := 60+20*b.toNat+(i:ℤ)
      have a := g z (by unfold z; omega)
      rw [taken_iff (by unfold z; omega),taken_iff (by unfold z; omega)] at a
      rw [show z%20=(i:ℤ) by unfold z;omega,
          show (z+p)%20=((i:ℤ)+(p%20).toNat)%20 by unfold z;omega] at a
      exact a
    refine ⟨?_,d⟩
    by_contra! u
    apply last_missing
    apply (g 43 (by omega)).mpr
    rw [taken_iff (by omega),show (43+p)%20=3 by omega]
    decide
  rintro ⟨a,d⟩ z h
  rw [taken_iff (by omega),taken_iff (by omega),show (z+p)%20=z%20 by omega]

theorem forty_nine : answers 49=[(10,2,1,17,2,1)] ∧ answers 29=[] := by
  decide +kernel

end Shores.Grading

end Hex.Honey
