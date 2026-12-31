import TrellisReal
import SummitWhole

/-! Count congruence classes in each of the five response types, using the four last trees and the signed row. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

open Census16 PointGroup

def mass (i : Fin 5) : ℕ := match i.val with
  | 0 => 2051671
  | 1 => 117400
  | 2 => 1950
  | 3 => 12370
  | _ => 27409

theorem combine (t : CountsClasses (fun A => Optimal A 10) 2210800)
    (a : CountsClasses (OfTree 13) 2038) (b : CountsClasses (OfTree 20) 42090)
    (c : CountsClasses (OfTree 27) 75310) (d : CountsClasses (OfTree 29) 25371)
    (e : CountsClasses (OfTree 32) 12370) (s : CountsClasses NegativeTen 1950) :
    ∀ i : Fin 5, CountsClasses (Family i) (mass i) := by
  have a₁ : CountsClasses (Family 1) 117400 :=
    (unite b c (fun _ => disjoint_trees (by decide +kernel))).rewrite (fun A => (rows A).1.symm)
  have a₂ : CountsClasses (Family 2) 1950 :=
    s.rewrite (fun A => row28.trans (rows A).2.1.symm)
  have a₃ : CountsClasses (Family 3) 12370 := e.rewrite (fun A => (rows A).2.2.1.symm)
  have a₄ : CountsClasses (Family 4) 27409 :=
    (unite a d (fun _ => disjoint_trees (by decide +kernel))).rewrite (fun A => (rows A).2.2.2.symm)
  have x := unite a₃ a₄ (fun _ u v => (by decide : (3 : Fin 5) ≠ 4) (different u v))
  have y := unite a₂ x (by
    rintro A u (v|v)
    · exact (by decide : (2 : Fin 5) ≠ 3) (different u v)
    exact (by decide : (2 : Fin 5) ≠ 4) (different u v))
  have z := unite a₁ y (by
    rintro A u (v|v|v)
    · exact (by decide : (1 : Fin 5) ≠ 2) (different u v)
    · exact (by decide : (1 : Fin 5) ≠ 3) (different u v)
    exact (by decide : (1 : Fin 5) ≠ 4) (different u v))
  obtain ⟨m,u⟩ := subcount t (preserved 0) (fun _ h => h.1)
  have w := unite u z (by
    rintro A h (v|v|v|v)
    · exact (by decide : (0 : Fin 5) ≠ 1) (different h v)
    · exact (by decide : (0 : Fin 5) ≠ 2) (different h v)
    · exact (by decide : (0 : Fin 5) ≠ 3) (different h v)
    exact (by decide : (0 : Fin 5) ≠ 4) (different h v))
  have f := t.unique (w.rewrite (by
    intro A
    constructor
    · rintro (p|p|p|p|p) <;> exact p.1
    intro o
    obtain ⟨j,q⟩ := all o
    fin_cases j
    · exact .inl q
    · exact .inr (.inl q)
    · exact .inr (.inr (.inl q))
    · exact .inr (.inr (.inr (.inl q)))
    exact .inr (.inr (.inr (.inr q)))))
  rw [show m=2051671 by omega] at u
  intro j
  fin_cases j
  · exact u
  · exact a₁
  · exact a₂
  · exact a₃
  exact a₄

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
