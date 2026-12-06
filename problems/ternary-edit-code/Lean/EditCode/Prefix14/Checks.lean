import EditCode.PrefixProfiles
import EditCode.PackedAdj

namespace EditCode.PackedSections.Fourteen

def check (a b : Nat) : Bool :=
  if a+b ≤ 14 && 14-(a+b) ≤ 6 then
    !test PackedAdj.adj (sortedPlan a b (14-(a+b)) 22) BitSearch.whole
  else true

theorem joined (h : ∀ a : Fin 7, ∀ b : Fin 7, check a.val b.val = true) :
    zeroRowCheck PackedAdj.adj 14 = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  exact h ⟨a,List.mem_range.mp ha⟩ ⟨b,List.mem_range.mp hb⟩

end EditCode.PackedSections.Fourteen
