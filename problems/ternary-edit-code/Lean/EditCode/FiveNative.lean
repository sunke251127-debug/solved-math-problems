import EditCode.FiveGraph

namespace EditCode.Five.Native

/-- The three calls enumerate every compatible six-word anchor in its section.
The checked search and its semantic soundness are defined in FiveGraph.
These evaluations use Lean's native evaluator and its associated trust axiom. -/
theorem noSixPlusTen : ∀ s : Fin 3, trySection s 6 10 = false := by native_decide

theorem upper {c : List Vertex} (hc : c.Pairwise (fun a b => 3 ≤ editDistance (digits a) (digits b))) :
    c.length ≤ 15 := upper_of_checks noSixPlusTen hc

theorem noSevenPlusFive : ∀ s : Fin 3, trySection s 7 5 = false := by native_decide

theorem length_le_eleven_of_seven {c : List Vertex} {s : Fin 3}
    (hc : c.Pairwise (fun a b => 3 ≤ editDistance (digits a) (digits b)))
    (h : 7 ≤ (c.filter (fun v => first v == s)).length) : c.length ≤ 11 := by
  apply Nat.le_of_not_gt
  intro hlen
  have yes := section_complete hc (k := 7) (r := 5) h (by omega)
  simp [noSevenPlusFive] at yes

end EditCode.Five.Native
