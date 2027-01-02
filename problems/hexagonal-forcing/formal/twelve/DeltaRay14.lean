import DeltaShow
import TrineW14x2Test
import Delta14x0p0
import Delta14x0p1
import Delta14x0p2
import Delta14x1p0
import Delta14x1p1
import Delta14x1p2

/-! A concrete infinite family. The same terminal components are followed through every 35-cell extension. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

namespace Shores.Delta
open Harbors Grow.Rooms World
variable {A B C X : Finset Pt} {x y p o : Pt} {k : ℕ} {D : World} {t : D.Gate}
open Grow.TrineW14x2

theorem six_ray (n : ℕ) :
    ∃ (D : World) (t s : D.Gate), Optimal D.A (14+4*n) ∧ variation D.A=6 ∧
      t≠s ∧ D.forks 3={t,s} ∧
      D.widths t={57+35*n,84,97+35*n} ∧
      D.widths s={57,84+35*n,97+35*n} := by
  obtain ⟨D,a,v⟩ := seed.iterate (by decide) (by rw [formula];decide +kernel) n
  have d : 3≤14+4*n := by omega
  obtain ⟨t,l,t',rt⟩ := v.keep_fork d a away0 marked0
  obtain ⟨s,j,s',rs⟩ := v.keep_fork d a away1 marked1
  have diff : t≠s := by
    intro q
    have w := v.faithful (t'.symm.trans ((congrArg Subtype.val q).trans s'))
    exact (by decide : (0 : Fin 69)≠57) w
  have h := copied a v
  have ar : D.A.card=119+35*n := by
    have x := a.2.2.2.trans (main_result.2.2 _ d).1
    omega
  have e : D.A.card-layout.toFinset.card=35*n := by
    rw [show layout.toFinset.card=119 by decide +kernel,ar]
    omega
  have b0 := Delta14x0p0.sample.keep h d a rt
  have b1 := Delta14x0p1.sample.keep h d a rt
  have b2 := Delta14x0p2.sample.keep h d a rt
  have b3 := Delta14x1p0.sample.keep h d a rs
  have b4 := Delta14x1p1.sample.keep h d a rs
  have b5 := Delta14x1p2.sample.keep h d a rs
  simp only [Bool.false_eq_true, ite_false,ite_true,add_zero,e] at b0 b1 b2 b3 b4 b5
  have w := named (D.widths_triple d a l).size b0 b1 b2 (by omega) (by omega) (by omega)
  have q := named (D.widths_triple d a j).size b3 b4 b5 (by omega) (by omega) (by omega)
  refine ⟨D,t,s,a,?_,diff,pair_of d a l j diff,w,q⟩
  refine seen_six d a l j diff ?_
  rw [w,q]
  intro x i y u
  simp at i u
  omega

end Shores.Delta
end Hex.Honey
