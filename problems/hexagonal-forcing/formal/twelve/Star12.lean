import StarIsometries
import StarKeys
import StarMoments
import Seed12

/-! Exact classification, ordinary and orientation-preserving counts for the four-arm class at twelve. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


namespace Star12
open Quartic

theorem complete : desk.shapes.length=55 ∧ Represents (Class12 .star4)
    (fun i : Fin desk.shapes.length => (desk.shapes.get i).toFinset) :=
  Desk12.catalogue Seed12.initial boards stocks all_pairs normalized exact_keys distinct
    (by decide +kernel)

theorem count : CountsClasses (Class12 .star4) 55 := by
  have u (n : ℕ) (e : desk.shapes.length=n) : CountsClasses (Class12 .star4) n := by
    subst n
    exact ⟨_,complete.2⟩
  exact u 55 complete.1

theorem count_iff (n : ℕ) : CountsClasses (Class12 .star4) n ↔ n=55 :=
  ⟨fun t => t.unique count,fun e => e.symm ▸ count⟩

theorem analysis : Analysis (Class12 .star4) desk.shapes 55 0 10 :=
  measured_analysis signs unique_values complete.1 (fun e a => e.class12 a)
    (boards.keeper Seed12.initial) (fun _ => cover_star12 (normalized.cover all_pairs stocks))

theorem breakdown :
    CountsClasses (fun A => Class12 .star4 A ∧ ParityMotion true A A) 0 ∧
    CountsClasses (fun A => Class12 .star4 A ∧ HalfTurn A) 10 ∧
    CountsClasses (fun A => Class12 .star4 A ∧ Asymmetric A) 45 ∧
    DirectCount (Class12 .star4) 110 :=
  ⟨analysis.mirror_count,analysis.half_count,analysis.asymmetric_count,analysis.direct_count⟩

end Star12

end Hex.Honey.Grow
