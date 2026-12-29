import RoomBounds
import Rim5x16Ray
import Rim6x16Ray
import Rim7x16Ray
import Rim8x16Ray
import Rim9x94Ray
import Rim9x136Ray
import Rim10x136Ray
import TrineW5x2Ray
import TrineW6x2Ray
import TrineW9x2Ray
import TrineW10x2Ray
import TrineW10x2bRay

/-! Exact spectrum of terminal shapes as the forcing number varies, including the singleton exception. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

theorem full16 (hk : 5≤k) : RealAt k 16 := by
  obtain ⟨j,e⟩ : ∃ j, k=5+4*j ∨ k=6+4*j ∨ k=7+4*j ∨ k=8+4*j :=
    ⟨(k-5)/4,by omega⟩
  rcases e with rfl|rfl|rfl|rfl
  · exact ray5x16 j
  · exact ray6x16 j
  · exact ray7x16 j
  exact ray8x16 j

theorem full26 (hk : 5≤k) : RealAt k 26 := by
  obtain ⟨j,e⟩ : ∃ j, k=5+4*j ∨ k=6+4*j ∨ k=7+4*j ∨ k=8+4*j :=
    ⟨(k-5)/4,by omega⟩
  rcases e with rfl|rfl|rfl|rfl
  · exact ray5x26 j
  · exact ray6x26 j
  · exact ray7x26 j
  exact ray8x26 j

theorem full34 (hk : 5≤k) (r : k%4=1 ∨ k%4=2) : RealAt k 34 := by
  obtain ⟨j,e⟩ : ∃ j, k=5+4*j ∨ k=6+4*j :=
    ⟨(k-5)/4,by omega⟩
  rcases e with rfl|rfl
  · exact ray5x34 j
  exact ray6x34 j

theorem full94 (hk : 9≤k) (r : k%4=1 ∨ k%4=2) : RealAt k 94 := by
  obtain ⟨j,e⟩ : ∃ j, k=9+4*j ∨ k=10+4*j :=
    ⟨(k-9)/4,by omega⟩
  rcases e with rfl|rfl
  · exact ray9x94 j
  exact ray10x94 j

theorem full136 (hk : 9≤k) (r : k%4=1 ∨ k%4=2) : RealAt k 136 := by
  obtain ⟨j,e⟩ : ∃ j, k=9+4*j ∨ k=10+4*j :=
    ⟨(k-9)/4,by omega⟩
  rcases e with rfl|rfl
  · exact ray9x136 j
  exact ray10x136 j

theorem full168 (hk : 9≤k) (r : k%4=1 ∨ k%4=2) : RealAt k 168 := by
  obtain ⟨j,e⟩ : ∃ j, k=9+4*j ∨ k=10+4*j :=
    ⟨(k-9)/4,by omega⟩
  rcases e with rfl|rfl
  · exact ray9x168 j
  exact ray10x168 j

theorem exact_types : RealAt k m ↔ TerminalRule k m := by
  refine ⟨necessary,?_⟩
  rintro (⟨rfl,rfl⟩|⟨h,rfl⟩|⟨h,rfl|rfl⟩|⟨h,r,rfl⟩|⟨h,r,rfl|rfl|rfl⟩)
  · exact one_iff.mpr rfl
  · exact two_all h
  · exact full16 h
  · exact full26 h
  · exact full34 h r
  · exact full168 h r
  · exact full94 h r
  exact full136 h r

theorem periodic (hk : 7≤k) (m : ℤ) : RealAt (k+4) m ↔ RealAt k m := by
  rw [exact_types,exact_types]
  unfold TerminalRule
  omega

theorem least_period {s p : ℕ} (hp : 0<p)
    (e : ∀ k, s≤k → ∀ m, RealAt (k+p) m ↔ RealAt k m) :
    4 ∣ p ∧ 7≤s := by
  have h (k) (q : s≤k) : TerminalRule (k+p) 168 ↔ TerminalRule k 168 := by
    rw [← exact_types,← exact_types]
    exact e k q 168
  have r := h (9+4*s) (by omega)
  have w := h (10+4*s) (by omega)
  unfold TerminalRule at r w
  have d : 4 ∣ p := by omega
  refine ⟨d,?_⟩
  by_contra! z
  have a := h 6 (by omega)
  unfold TerminalRule at a
  omega

end Grow.Rooms

end Hex.Honey
