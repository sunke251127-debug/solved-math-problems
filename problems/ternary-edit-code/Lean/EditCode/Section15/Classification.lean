import EditCode.Section15.Visit
import EditCode.Section15.Catalogue
import EditCode.FiveKernelTable
import EditCode.FiveBridge

namespace EditCode.FixedSection.Section15

def prependZero (v : Five.Vertex) : Word := ⟨v.val, by have := v.isLt; omega⟩

def recognized (chosen : List Five.Vertex) : Bool :=
  let words := chosen.map prependZero
  catalogue.any fun s => s.core.all words.contains

def finishAnchor (chosen us : List Five.Vertex) : Bool :=
  visit Five.Packed.edge true (fun picked _ => recognized picked)
    us.length 10 us [] chosen

def classify (s : Digit) (k : Nat := 5) : Bool :=
  let vs := Five.anchors s
  visit Five.Packed.edge false finishAnchor vs.length k vs (List.finRange 243) []

theorem classified_of_check (c : List Five.Vertex)
    (hc : c.Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)))
    (hl : 15 ≤ c.length) (checked : ∀ s : Digit, classify s = true) :
    ∃ entry ∈ catalogue, ∀ x ∈ entry.core, x ∈ c.map prependZero := by
  have he : c.Pairwise (fun a b => Five.Packed.edge a b = true) :=
    hc.imp (fun {_ _} h => Five.Packed.edge_of_compatible h)
  have h5 : ∃ s : Digit, 5 ≤ symbolCount c Five.first s := by
    apply Classical.byContradiction
    intro no
    have h0 : ¬ 5 ≤ symbolCount c Five.first 0 := fun h => no ⟨0,h⟩
    have h1 : ¬ 5 ≤ symbolCount c Five.first 1 := fun h => no ⟨1,h⟩
    have h2 : ¬ 5 ≤ symbolCount c Five.first 2 := fun h => no ⟨2,h⟩
    have := symbolCount_sum c Five.first
    omega
  obtain ⟨s,hs⟩ := h5
  obtain ⟨A,B,hA,hab,ha,hb,hcross,hAm,hBm⟩ :=
    Anchored.split_hits (R := fun a b => Five.Packed.edge a b = true)
      Five.Packed.symm (fun w => Five.first w == s) he 5 hs
  have hp : ∀ x ∈ A, x ∈ Five.anchors s :=
    fun x hx => List.mem_filter.mpr ⟨by simp, (hAm x hx).2⟩
  obtain ⟨picked,us,hpa,hu,ok⟩ :=
    visit_complete Five.Packed.edge false finishAnchor Five.Packed.symm Five.Packed.irrefl
      (Nat.le_refl _) ha hp (Nat.le_of_eq hA.symm) hcross
      (by simp : ∀ y ∈ B, y ∈ List.finRange 243) (checked s)
  obtain ⟨words,_,hw,_,hit⟩ :=
    visit_complete Five.Packed.edge true (fun picked _ => recognized picked)
      Five.Packed.symm Five.Packed.irrefl (Nat.le_refl _) (B := []) hb hu
      (by omega : 10 ≤ B.length) (by simp) (by simp) ok
  obtain ⟨entry,hm,sub⟩ := List.any_eq_true.mp hit
  refine ⟨entry,hm,fun x hx => ?_⟩
  have hmem := List.all_eq_true.mp sub x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
  apply List.mem_map.mpr
  refine ⟨y,?_,rfl⟩
  rcases hw y hy with h | h
  · exact hBm y h
  · rcases hpa y h with h' | h'
    · exact (hAm y h').1
    · simp at h'

theorem zeroSection_classified (checked : ∀ s : Digit, classify s = true)
    (c : List Word) (hc : ValidCode c) (hl : 15 ≤ symbolCount c firstSymbol 0) :
    ∃ entry ∈ catalogue, ∀ w ∈ entry.core, w ∈ c := by
  have hlen : 15 ≤ (rowProjection c 0).length := by
    simpa only [rowProjection, List.length_map, symbolCount] using hl
  obtain ⟨entry,hm,sub⟩ :=
    classified_of_check _ (rowProjection_valid hc 0) hlen checked
  refine ⟨entry,hm,fun w hw => ?_⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (sub w hw)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hz, hzero⟩ := List.mem_filter.mp hz
  have hz' := congrArg Fin.val (beq_iff_eq.mp hzero)
  change z.val / 243 = 0 at hz'
  have eq : prependZero (tailIndex z) = z := Fin.ext (by change z.val % 243 = z.val; omega)
  simpa only [eq] using hz

end EditCode.FixedSection.Section15
