import TrellisProbe
import PathFacts
import ShoreCount

/-! Every response type occurs on asymmetric optima. This gives sharp necessary conditions even for asymmetric inputs. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

open Books.Sections.Policy Census16 PointGroup

theorem by_tree {r : ℕ} (v : OfTree r A) :
    Family i A ↔ Pattern (sheet r) i := by
  have o := v.1
  obtain ⟨M,b⟩ := o.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr o.1,b⟩
  obtain ⟨u,h,e⟩ := exhibit_entry (D:=D) o
  have g := unique_frame e v (Congruent.refl _)
  rw [← g]
  exact row (D:=D) h e

theorem preserved (i : Fin 5) : Stable (Family i) := by
  intro A B e a
  obtain ⟨r,_,q⟩ := labels_exist a.1
  exact (by_tree (stable_tree e (show OfTree (r+1) A from q))).mpr
    ((by_tree (show OfTree (r+1) A from q)).mp a)

theorem live (i : Fin 5) : ∃ D : World, Asymmetric D.A ∧ Family i D.A := by
  have h : ∀ j : Fin 5, ∃ r ∈ ([0,19,27,31,12] : List ℕ),
      r ∈ cases32 ∧ Pattern (sheet (r+1)) j := by decide +kernel
  obtain ⟨r,_,v,p⟩ := h i
  obtain ⟨A,u,q⟩ := realized v
  have t := (by_tree (show OfTree (r+1) A from q)).mpr p
  obtain ⟨M,b⟩ := t.1.2.1
  exact ⟨⟨A,M,flat_iff_holeFree.mpr t.1.1,b⟩,u,t⟩

def Solves (P : Finset Pt → Prop) (x y : ℕ) :=
  ∀ D E : World, P D.A → P E.A → Optimal D.A 10 → Optimal E.A 10 →
    excess D.A x=excess E.A x → excess D.A y=excess E.A y →
    D.forkSizes=E.forkSizes

theorem solve_iff {P : Finset Pt → Prop} (p : ∀ A, Asymmetric A → P A) :
    Solves P x y ↔ pair x y := by
  rw [← pairs]
  constructor
  · intro f i j a b
    obtain ⟨D,u,z⟩ := live i
    obtain ⟨E,v,w⟩ := live j
    have t := f D E (p _ u) (p _ v) z.1 w.1
      ((z.2 x).trans (a.trans (w.2 x).symm)) ((z.2 y).trans (b.trans (w.2 y).symm))
    exact different z ((observed_iff z.1).mp (t.trans ((observed_iff w.1).mpr w)))
  intro h D E _ _ d e a b
  obtain ⟨i,f,r⟩ := exists_profile d
  obtain ⟨j,g,s⟩ := exists_profile e
  have k := h i j ((f x).symm.trans (a.trans (g x))) ((f y).symm.trans (b.trans (g y)))
  exact r.trans ((congrArg book k).trans s.symm)

theorem minimum : Solves (fun _ => True) 49 62 ∧ Solves (fun _ => True) 49 79 ∧
    ∀ m, ¬Solves Asymmetric m m := by
  refine ⟨(solve_iff (fun _ _ => trivial)).mpr (by decide),
    (solve_iff (fun _ _ => trivial)).mpr (by decide),fun m h => ?_⟩
  exact not_one m (pairs.mpr ((solve_iff (fun _ a => a)).mp h))

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
