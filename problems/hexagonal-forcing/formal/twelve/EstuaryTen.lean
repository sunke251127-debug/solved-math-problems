import EstuaryCatalog
import CutTests

/-! The previous order-ten census meets exactly the same specification, including rows with a loss. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
open Sections
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ} {g : Sheet}

theorem ten_catalog : Catalog 10 album := by
  refine ⟨by decide,?_,?_,?_,[2,20,33,51,64,81],by decide +kernel⟩
  · intro D a
    obtain ⟨b,m,r⟩ := exhibit_entry a
    exact ⟨b.1,List.mem_map_of_mem m,r.2.2 D rfl⟩
  · rw [formula]
    decide +kernel
  intro b m
  have h : b.1 ∈ shelf := by
    rw [← album_all]
    exact List.mem_map_of_mem m
  obtain ⟨D,a,_⟩ := asymmetric_world h
  exact ⟨D,a.1,a.2.2 D rfl⟩

theorem thirty_two : TreeCount 10 32 := ten_catalog.size

end Estuary

end Hex.Honey.Books
