import EditCode.FiveKernelBridge
import EditCode.FiveCase7_0
import EditCode.FiveRelabel

namespace EditCode.Five.Kernel
theorem length_le_eleven_of_seven {c : List Vertex} {s : Fin 3}
    (hc : c.Pairwise (fun a b => 3 ≤ editDistance (digits a) (digits b)))
    (h : 7 ≤ (c.filter (fun v => first v == s)).length) : c.length ≤ 11 := by
  apply Nat.le_of_not_gt
  intro hlen
  have count : 7 ≤ ((c.map (relabel s)).filter (fun v => first v == 0)).length := by
    rwa [relabel_count]
  have yes := Packed.section_sound (s := 0) (k := 7) (r := 5)
    (relabel_pairwise s hc) count (by simpa using hlen)
  simp [Packed.case7_0] at yes
end EditCode.Five.Kernel
