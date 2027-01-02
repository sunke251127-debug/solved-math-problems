import SkeletonReading
import CanopyDomain

/-! Counting across orders. A class is defined by the full labelled graph, with no order attached to its name. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Skeleton
open Sections Estuary
variable {n m : ℕ} {u : E.Gate} {w : List ℕ}


open Canopy Estuary.Lagoon

def Across (N : ℕ) : Prop :=
  ∃ F : Fin N → World, (∀ i, ∃ k, Canopy.Eligible k ∧ Optimal (F i).A k) ∧
    ∀ ⦃k : ℕ⦄, Canopy.Eligible k → ∀ ⦃D : World⦄, Optimal D.A k →
      ∃! i : Fin N, CommonTree (F i) D

theorem global_count {C : ℕ → List Capsule} {K l : List ℕ}
    (h : Survey C K) (d : ((series C K).flatten.map (Observe l)).Nodup) :
    Across (series C K).flatten.length := by
  let T := (series C K).flatten
  have u (i : Fin T.length) :
      ∃ k, Canopy.Eligible k ∧ ∃ D : World, Optimal D.A k ∧ tally D=histogram (T.get i) :=
    h.included (List.get_mem _ _)
  choose r g F a f using u
  refine ⟨F,fun i => ⟨_,g i,a i⟩,?_⟩
  intro k s D b
  obtain ⟨v,t,e⟩ := h.full s b
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp t
  have p : tally (F i)=tally D := (f i).trans e
  have m : r i=k := identify_order (g i).1 (a i) s.1 b p
  have x : Optimal (F i).A k := m ▸ a i
  refine ⟨i,((h.atlas k s).full x b).mpr p,?_⟩
  intro j w
  obtain ⟨R⟩ := forget (g j).1 (a j) s.1 b w
  have eq := R.measured (g j).1 (a j) s.1 b
  have q : histogram (T.get j)=histogram (T.get i) :=
    (f j).symm.trans (eq.trans e.symm)
  have z : Observe l (T.get j)=Observe l (T.get i) := by rw [Observe,Observe,q]
  have v := List.inj_on_of_nodup_map d (List.get_mem T j) (List.get_mem T i) z
  exact (d.of_map _).get_inj_iff.mp v

end Skeleton

end Hex.Honey.Books
