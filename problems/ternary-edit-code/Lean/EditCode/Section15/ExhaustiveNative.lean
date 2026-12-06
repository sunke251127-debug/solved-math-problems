import EditCode.Section15.TripleNative
import EditCode.Section15.Native
import EditCode.Orbit

namespace EditCode.FixedSection.Section15.Native

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalogue_exhaustive (c : List Word) (hc : ValidCode c)
    (hl : 15 ≤ symbolCount c firstSymbol 0) :
    ∃ entry ∈ catalogue, ∀ w ∈ entry.core, w ∈ c := by
  have hlen : 15 ≤ (rowProjection c 0).length := by
    simpa only [rowProjection, List.length_map, symbolCount] using hl
  obtain ⟨entry,hm,sub⟩ :=
    triple_classified tripleVerified _ (rowProjection_valid hc 0) hlen
  refine ⟨entry,hm,fun w hw => ?_⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (sub w hw)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hz, hzero⟩ := List.mem_filter.mp hz
  have hz' := congrArg Fin.val (beq_iff_eq.mp hzero)
  change z.val / 243 = 0 at hz'
  have eq : prependZero (tailIndex z) = z := Fin.ext (by change z.val % 243 = z.val; omega)
  simpa only [eq] using hz

theorem zeroSection_upper {c : List Word} (hc : ValidCode c)
    (hl : 15 ≤ symbolCount c firstSymbol 0) : c.length ≤ 35 := by
  obtain ⟨entry,hm,full⟩ := catalogue_exhaustive c hc hl
  exact upper hm hc full

theorem anySection_upper {c : List Word} (hc : ValidCode c) (i : Digit)
    (hl : 15 ≤ symbolCount c firstSymbol i) : c.length ≤ 35 := by
  obtain ⟨other,hv,he,hcount⟩ := ProfileCensus.realize_section_zero c hc i
  have bound := zeroSection_upper hv (by rw [hcount]; exact hl)
  omega

end EditCode.FixedSection.Section15.Native
