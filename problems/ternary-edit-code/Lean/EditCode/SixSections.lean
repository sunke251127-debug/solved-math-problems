import EditCode.MatrixSearch

namespace EditCode.SixSections

open MatrixSearch (edge edge_spec edge_symm edge_irrefl)

def second (w : Word) : Digit := ⟨(w.val / 81) % 3,Nat.mod_lt _ (by decide)⟩
def inRow (s : Digit) (w : Word) : Bool := firstSymbol w == s
def inBlock (s t : Digit) (w : Word) : Bool := inRow s w && second w == t

/-- Select a words with two prescribed leading digits, complete the first row
    up to k, then seek r more words in its common neighborhood. -/
def test (s t : Digit) (a k r : Nat) : Bool :=
  let words := List.finRange 729
  let block := words.filter (inBlock s t)
  let finish := fun (us : List Word) => Search.coloredClique edge us.length r us
  let row := fun (us : List Word) =>
    let p := us.filter (inRow s)
    Anchored.search edge finish p.length (k-a) p us
  Anchored.search edge row block.length a block words

theorem complete {s : Digit} {a k r : Nat} {c : List Word} (hc : ValidCode c)
    (hrow : k ≤ symbolCount c firstSymbol s) (hsize : k+r ≤ c.length)
    (density : 3*(a-1) < k) :
    ∃ t : Digit, test s t a k r = true := by
  have hpair := hc.imp (S := fun x y => edge x y = true)
    (fun {x y} h => (edge_spec x y).mpr h)
  obtain ⟨row,extra,hlen,htotal,hr,he,hcross,hrowMem,_⟩ :=
    Anchored.split_hits (R := fun x y => edge x y = true) edge_symm (inRow s) hpair k hrow
  have hh : ∃ t : Digit, a ≤ symbolCount row second t := by
    apply Classical.byContradiction
    intro h
    have h0 : ¬ a ≤ symbolCount row second 0 := fun ht => h ⟨0,ht⟩
    have h1 : ¬ a ≤ symbolCount row second 1 := fun ht => h ⟨1,ht⟩
    have h2 : ¬ a ≤ symbolCount row second 2 := fun ht => h ⟨2,ht⟩
    have := symbolCount_sum row second
    omega
  obtain ⟨t,ht⟩ := hh
  obtain ⟨A,B,hA,hs,ha,hb,hab,hAm,hBm⟩ :=
    Anchored.split_hits (R := fun x y => edge x y = true) edge_symm
      (fun w => second w == t) hr a ht
  refine ⟨t,?_⟩
  unfold test
  apply Anchored.complete edge _ edge_symm edge_irrefl (Nat.le_refl _) (A := A) (B := B ++ extra) ha
  · intro x hx
    have hp := hAm x hx
    exact List.mem_filter.mpr ⟨by simp, by simp [inBlock, (hrowMem x hp.1).2, hp.2]⟩
  · omega
  · intro x hx y hy
    exact (List.mem_append.mp hy).elim (hab x hx y) (hcross x (hAm x hx).1 y)
  · simp
  · intro us hu
    apply Anchored.complete edge _ edge_symm edge_irrefl (Nat.le_refl _) (A := B) (B := extra) hb
    · intro x hx
      exact List.mem_filter.mpr ⟨hu x (List.mem_append_left _ hx),(hrowMem x (hBm x hx)).2⟩
    · omega
    · exact fun x hx => hcross x (hBm x hx)
    · exact fun y hy => hu y (List.mem_append_right _ hy)
    · intro vs hv
      exact Search.coloredClique_complete edge edge_symm edge_irrefl (Nat.le_refl _)
        he hv (by omega)

theorem row_bound {s : Digit} {a k r : Nat} (density : 3*(a-1) < k)
    (checked : ∀ t : Digit, test s t a k r = false) {c : List Word}
    (hc : ValidCode c) (hsize : k+r ≤ c.length) : symbolCount c firstSymbol s < k := by
  apply Nat.lt_of_not_ge
  intro hrow
  obtain ⟨t,yes⟩ := complete hc hrow hsize density
  simp [checked] at yes

end EditCode.SixSections
