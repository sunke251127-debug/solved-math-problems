import GrowCore

/-! Combining independent batches of local growth or screening certificates. -/
namespace Hex.Honey.Grow
variable {S T : Stock} {P : List Pt → Prop}

def OnStock (P : List Pt → Prop) (L : Stock) := ∀ B ∈ L, P B

theorem OnStock.cons {B : List Pt} (h : P B) (v : OnStock P S) : OnStock P (B::S) := by
  intro X m
  rcases List.mem_cons.mp m with rfl|e
  · exact h
  exact v X e

theorem OnStock.nil (P : List Pt → Prop) : OnStock P [] := by simp [OnStock]

theorem OnStock.add (h : OnStock P S) (v : OnStock P T) : OnStock P (S++T) := by
  intro X m
  exact (List.mem_append.mp m).elim (h X) (v X)

theorem OnStock.of_eq {U : Stock} (h : OnStock P S) (e : S=U) : OnStock P U := e ▸ h

end Hex.Honey.Grow
