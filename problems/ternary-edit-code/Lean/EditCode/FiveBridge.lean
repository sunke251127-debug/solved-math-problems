import EditCode.Cell
import EditCode.FiveGraph

namespace EditCode

def tailIndex (w : Word) : Five.Vertex := ⟨w.val % 243, by omega⟩
def frontIndex (w : Word) : Five.Vertex := ⟨w.val / 3, by have := w.isLt; omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem fiveDigits_spec : ∀ w : Word,
    digits w = firstSymbol w :: Five.digits (tailIndex w) ∧
    digits w = Five.digits (frontIndex w) ++ [lastSymbol w] ∧
    Five.first (frontIndex w) = firstSymbol w := by decide

def rowProjection (xs : List Word) (i : Digit) :=
  (symbolSection xs firstSymbol i).map tailIndex
def colProjection (xs : List Word) (j : Digit) :=
  (symbolSection xs lastSymbol j).map frontIndex

theorem rowProjection_valid {xs : List Word} (hc : ValidCode xs) (i : Digit) :
    (rowProjection xs i).Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) := by
  have hv : ValidCode (symbolSection xs firstSymbol i) := hc.sublist (List.filter_sublist ..)
  apply List.pairwise_map.mpr
  apply hv.imp_of_mem
  intro a b ha hb hab
  have h := List.mem_filter.mp ha
  have g := List.mem_filter.mp hb
  have hf : firstSymbol a = firstSymbol b := (beq_iff_eq.mp h.2).trans (beq_iff_eq.mp g.2).symm
  simpa only [Compatible, distance, (fiveDigits_spec a).1, (fiveDigits_spec b).1, hf,
    editDistance_cancel_prefix] using hab

theorem colProjection_valid {xs : List Word} (hc : ValidCode xs) (j : Digit) :
    (colProjection xs j).Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) := by
  have hv : ValidCode (symbolSection xs lastSymbol j) := hc.sublist (List.filter_sublist ..)
  apply List.pairwise_map.mpr
  apply hv.imp_of_mem
  intro a b ha hb hab
  have h := List.mem_filter.mp ha
  have g := List.mem_filter.mp hb
  have hl : lastSymbol a = lastSymbol b := (beq_iff_eq.mp h.2).trans (beq_iff_eq.mp g.2).symm
  simpa only [Compatible, distance, (fiveDigits_spec a).2.1, (fiveDigits_spec b).2.1, hl,
    editDistance_cancel_suffix] using hab

theorem projected_first_count (xs : List Word) (i j : Digit) :
    ((colProjection xs j).filter (fun x => Five.first x == i)).length = endMatrix xs i j := by
  simp [colProjection, endMatrix, symbolCount, symbolSection, List.filter_map,
    Function.comp_def, fun w => (fiveDigits_spec w).2.2, List.filter_filter, Bool.and_comm]

theorem code_le_forty_five_of_five
    (h : ∀ {c : List Five.Vertex}, c.Pairwise (fun a b => 3 ≤ editDistance (Five.digits a) (Five.digits b)) →
      c.length ≤ 15)
    (xs : List Word) (hc : ValidCode xs) : xs.length ≤ 45 := by
  have hr (i : Digit) : symbolCount xs firstSymbol i ≤ 15 := by
    simpa only [rowProjection, List.length_map, symbolCount] using h (rowProjection_valid hc i)
  have ht := symbolCount_sum xs firstSymbol
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  omega

end EditCode
