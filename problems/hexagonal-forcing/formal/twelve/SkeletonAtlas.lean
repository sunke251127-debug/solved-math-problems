import SkeletonUnion
import SkeletonDomain
import CanopyFixed
import CanopySpectrum

/-! The largest possible domain of unique recovery, the number of actual types in it and the optimal fixed tests, stated using only inputs of hexagonal systems. -/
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

theorem exact_order (hk : 3≤k) : Distinguishes k ↔ Admissible k := by
  constructor
  · intro r
    by_contra v
    obtain ⟨A,B,p,q,t,d,_⟩ := distinct hk (negative v)
    exact d ((r p q).mp t)
  exact fun v => complete hk (positive hk v).2

theorem largest {S : Set ℕ} (h : ∀ k ∈ S, 3≤k) :
    (∃ l : Finset ℕ, Recovers S l) ↔ S ⊆ {k | Canopy.Eligible k} := by
  constructor
  · rintro ⟨l,y⟩ k e
    exact ⟨h k e,of_not_not fun r => exclude y e (h k e) (negative r)⟩
  intro r
  have a := recover_iff.mpr Recovery.eight
  exact ⟨_,fun _ _ g b => a (r g) (r b)⟩

theorem size : Across 134 := by
  have e := Recovery.UninformedTests.checkUpper [2,20,24,29,37,46,59,72] (by decide +kernel)
  have d : (Recovery.everything.flatten.map (Observe [2,20,24,29,37,46,59,72])).Nodup :=
    e.2.2 _ List.mem_cons_self
  have a := global_count Recovery.tables d
  change Across Recovery.everything.flatten.length at a
  rwa [Recovery.total] at a

theorem sufficient :
    Recovers {k | Canopy.Eligible k} [2,20,24,29,37,46,59,72].toFinset :=
  recover_iff.mpr Recovery.eight

theorem tests : Finest (Recovers {k | Canopy.Eligible k}) 8 11 := by
  have e : Recovers {k | Canopy.Eligible k}=Uninformed :=
    funext fun _ => propext recover_iff
  rw [e]
  exact Recovery.all_orders.2

theorem essential (m : ℕ) :
    Canopy.Required (Recovers {k | Canopy.Eligible k}) 8 m ↔ m ∈ [2,24,37,59] := by
  have e : Recovers {k | Canopy.Eligible k}=Uninformed :=
    funext fun _ => propext recover_iff
  rw [e]
  exact Recovery.mandatory_uninformed m

end Skeleton

end Hex.Honey.Books
