import SizeAlphabet

/-! All order-ten size lists survive a three-equation test. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

def survives (n : ℕ) :=
  ((draw n sizes).filter (fun w => decide (layout w))).all fun w => shapeRows.contains w

theorem first_filter : survives 3=true := by decide +kernel

theorem second_filter : survives 4=true := by decide +kernel

theorem third_filter : survives 5=true := by decide +kernel

theorem filtered {n : ℕ} {w : List ℕ} (v : n ∈ [3,4,5]) (d : w ∈ draw n sizes)
    (h : layout w) : w ∈ shapeRows := by
  have z : survives n=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl
    · exact first_filter
    · exact second_filter
    · exact third_filter
  exact List.contains_iff_mem.mp ((List.all_eq_true.mp z) w
    (List.mem_filter.mpr ⟨d,decide_eq_true h⟩))

end Hex.Honey.Books
