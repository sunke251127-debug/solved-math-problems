import EditCode.FiveGraph
import EditCode.Isometry

namespace EditCode.Five

private def swapDigit (s a : Digit) : Digit :=
  if a = s then 0 else if a = 0 then s else a

private theorem swap_inj : ∀ s x y, swapDigit s x = swapDigit s y → x = y := by decide

def relabel (s : Digit) (v : Vertex) : Vertex :=
  let n := (digits v).foldl (fun n a => n * 3 + (swapDigit s a).val) 0
  ⟨n % 243, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem digit_relabel : ∀ s v, digits (relabel s v) = (digits v).map (swapDigit s) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem first_relabel : ∀ s v, (first (relabel s v) == 0) = (first v == s) := by
  decide +kernel

theorem relabel_pairwise {c : List Vertex} (s : Digit)
    (hc : c.Pairwise (fun a b => 3 ≤ editDistance (digits a) (digits b))) :
    (c.map (relabel s)).Pairwise (fun a b => 3 ≤ editDistance (digits a) (digits b)) := by
  apply List.pairwise_map.mpr
  exact hc.imp fun {a b} h => by
    simpa only [digit_relabel, editDistance_map _ (swap_inj s)] using h

theorem relabel_count (s : Digit) (c : List Vertex) :
    ((c.map (relabel s)).filter (fun v => first v == 0)).length =
      (c.filter (fun v => first v == s)).length := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    cases h : first x == s <;> simp [first_relabel, h, ih]

end EditCode.Five
