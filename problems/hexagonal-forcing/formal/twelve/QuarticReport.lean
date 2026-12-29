import QuarticRigid
import QuarticCode
import DirectTwin

/-! A checked book simultaneously supplies the ordinary catalogue,
the orbit tests and their symmetry counts. -/
namespace Hex.Honey.Grow
open Quartic Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {A B : Finset Pt} {S : Stock} {k n f h : ℕ}

structure FullReport (S : Stock) (k n f h : ℕ) : Prop where
  catalogue : Catalogue S k n
  analysis : Analysis (fun A => Optimal A k) S n f h
  free : ∀ ⦃A B⦄, Optimal A k → Optimal B k → (Congruent A B ↔ residue A=residue B)
  direct : ∀ ⦃A B⦄, Optimal A k → Optimal B k → (Direct A B ↔ signedLabel A=signedLabel B)

theorem QBook.report {v : List ℤ} {a : Buck 6} (p : QBook S k v a n f h)
    (b : Buck.distinct 6 a) (e : ∀ A, Optimal A k → Within S A) :
    FullReport S k n f h where
  catalogue := p.complete b e
  analysis := p.analysis b (fun x => x.convey) (fun X x => (p.valid X x).1) e
  free := fun _ _ x y => p.residue_iff b (e _ x) (e _ y)
  direct := fun _ _ x y => p.signed_iff b (e _ x) (e _ y)

namespace FullReport
variable (p : FullReport S k n f h)
include p

theorem tests (z : Optimal A k) :
    (ParityMotion true A A ↔ hand (moment A)=0) ∧
    (Turning A ↔ moment3 A=0) ∧ (Turning A ↔ HalfTurn A) ∧
    (Asymmetric A ↔ hand (moment A)≠0 ∧ moment3 A≠0) := by
  have s := p.analysis.signs z
  refine ⟨s.mirror.symm,s.only_half.trans s.half.symm,s.only_half,?_⟩
  rw [s.rigidity,← s.mirror,← s.half]

theorem symmetry_counts :
    CountsClasses (fun A => Optimal A k ∧ ParityMotion true A A) f ∧
    CountsClasses (fun A => Optimal A k ∧ HalfTurn A) h ∧
    CountsClasses (fun A => Optimal A k ∧ Asymmetric A) (n-f-h) ∧
    DirectCount (fun A => Optimal A k) (2*n-f) :=
  ⟨p.analysis.mirror_count,p.analysis.half_count,p.analysis.asymmetric_count,p.analysis.direct_count⟩

end FullReport
end Hex.Honey.Grow
