import EditCode.Row12Words
import EditCode.FourCatalogue
import EditCode.FiveKernelSeven
import EditCode.FiveBridge

namespace EditCode.Row12Groups

private def tailFour (v : Five.Vertex) : Four.Vertex := ⟨v.val%81, by omega⟩

set_option maxRecDepth 30000 in
private theorem digits_eq : ∀ v : Five.Vertex,
    Five.digits v = Five.first v :: Four.digits (tailFour v) := by decide +kernel

private theorem restore {w : Word} (h : firstSymbol w = 1) :
    makeWord (Five.first (tailIndex w)) (tailFour (tailIndex w)) = w := by
  have high := congrArg Fin.val h
  change w.val / 243 = 1 at high
  apply Fin.ext
  change 243 + 81*((w.val%243)/81) + ((w.val%243)%81) = w.val
  omega

/-- Pick exactly twelve words from row one and represent each secondary group by
a four-letter clique catalogue entry. Every represented word belongs to the original code. -/
theorem complete {c : List Word} (hc : ValidCode c) (hn : 12 ≤ symbolCount c firstSymbol 1) :
    ∃ q : Digit → Fin 7,
    ∃ ids : (s : Digit) → Fin (FourCatalogue.vertices (q s).val).size,
      (q 0).val + (q 1).val + (q 2).val = 12 ∧
      ∀ s : Digit, ∀ u ∈ (FourCatalogue.vertices (q s).val)[(ids s).val], makeWord s u ∈ c := by
  let ys := (rowProjection c 1).take 12
  have size : ys.length = 12 := by
    have bound : 12 ≤ (rowProjection c 1).length := by simpa [rowProjection,symbolCount] using hn
    simp [ys,List.length_take,Nat.min_eq_left bound]
  have good : ys.Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) := (rowProjection_valid hc 1).take
  let group := symbolSection ys Five.first
  have cap (s : Digit) : (group s).length < 7 := by
    apply Nat.lt_of_not_ge
    intro hi
    have bound := Five.Kernel.length_le_eleven_of_seven (s := s) good hi
    change ys.length ≤ 11 at bound
    omega
  let q := fun s : Digit => (⟨(group s).length,cap s⟩ : Fin 7)
  have choose (s : Digit) : ∃ i : Fin (FourCatalogue.vertices (q s).val).size,
      ((group s).map tailFour).Perm (FourCatalogue.vertices (q s).val)[i] := by
    apply FourCatalogue.complete
    · have gv : (group s).Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) := good.sublist List.filter_sublist
      apply List.pairwise_map.mpr
      apply gv.imp_of_mem
      intro x y hx hy hxy
      have xh := beq_iff_eq.mp (List.mem_filter.mp hx).2
      have yh := beq_iff_eq.mp (List.mem_filter.mp hy).2
      simpa only [digits_eq x,digits_eq y,xh,yh,editDistance_cancel_prefix] using hxy
    · simp [q]
  classical
  let ids := fun s => Classical.choose (choose s)
  refine ⟨q,ids,(symbolCount_sum ys Five.first).trans size,?_⟩
  intro s u hu
  have found := (Classical.choose_spec (choose s)).mem_iff.mpr hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp found
  obtain ⟨mem,first⟩ := List.mem_filter.mp hv
  have original : v ∈ rowProjection c 1 := List.mem_of_mem_take mem
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp original
  obtain ⟨source,one⟩ := List.mem_filter.mp hw
  rw [← beq_iff_eq.mp first, restore (beq_iff_eq.mp one)]
  exact source

end EditCode.Row12Groups
