import EditCode.FiveKernelTable
import EditCode.FiveCheck

namespace EditCode.Five.Packed

private theorem anchor_size : ∀ s : Fin 3, (anchors s).length = 81 := by decide +kernel

theorem section_sound {s : Fin 3} {k r : Nat} {c : List Vertex}
    (hc : c.Pairwise (fun a b => 3 ≤ editDistance (digits a) (digits b)))
    (hcount : k ≤ (c.filter (fun v => first v == s)).length)
    (hlen : k + r ≤ c.length) : sectionCheck s k r = true := by
  have hc' := hc.imp (fun {a b} h => edge_of_compatible (a := a) (b := b) h)
  obtain ⟨A,B,hl,hs,ha,hb,hab,hA,_⟩ := Anchored.split_hits
    (R := fun a b => edge a b = true) symm _ hc' k hcount
  apply Anchored.complete edge (finish r) symm irrefl (by simp [anchor_size]) ha
  · intro x hx
    exact List.mem_filter.mpr ⟨by simp, (hA x hx).2⟩
  · omega
  · exact hab
  · simp
  · intro us hsub
    by_cases hr : r = 5
    · simp only [finish, if_pos hr]
      exact Search.containsClique_complete edge symm irrefl (Nat.le_refl _) hb hsub (by omega)
    · simp only [finish, if_neg hr]
      exact Search.coloredClique_complete edge symm irrefl (Nat.le_refl _) hb hsub (by omega)

end EditCode.Five.Packed
