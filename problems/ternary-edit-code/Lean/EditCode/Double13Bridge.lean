import EditCode.Double13FilterBase

namespace EditCode.Double13

private theorem different {c : List Word} (hc : ValidCode c)
    {x y : Word} (hx : x ∈ c) (hy : y ∈ c) (hne : x ≠ y) : Compatible x y := by
  induction c with
  | nil => simp at hx
  | cons a as ih =>
    have ⟨ha,ht⟩ := List.pairwise_cons.mp hc
    rcases List.mem_cons.mp hx with he | htail
    · subst x
      exact ha y ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))
    · rcases List.mem_cons.mp hy with he | hy
      · subst y
        exact (ha x htail).symm
      · exact ih ht htail hy

private theorem projection_words {c : List Word} {i : Digit} {v : Tail}
    (mem : v ∈ rowProjection c i) : word i v ∈ c ∧ firstSymbol (word i v) = i := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hc,hr⟩ := List.mem_filter.mp hw
  have hr' : firstSymbol w = i := beq_iff_eq.mp hr
  rw [word_of_tail hr']
  exact ⟨hc,hr'⟩

/-- Any valid six-letter code meets all three row searches of the checker. -/
theorem rows_impossible {left right : Array Nat} {k0 k1 third : Nat}
    (lcover : Covers k0 left) (rcover : Covers k1 right)
    (tables : Tail → Nat) (allIds : Nat)
    (allHit : ∀ id : Fin right.size, allIds.testBit id.val = true)
    (tableHit : ∀ (id : Fin right.size) (x : Tail), right[id.val] &&& bad x = 0 →
      (tables x).testBit id.val = true)
    (checks : ∀ j : Fin left.size, rejectsCore tables allIds right third left[j.val] = true)
    {c : List Word} (hc : ValidCode c)
    (sz0 : symbolCount c firstSymbol 0 = k0) (sz1 : symbolCount c firstSymbol 1 = k1)
    (sz2 : third ≤ symbolCount c firstSymbol 2) : False := by
  obtain ⟨l,ls⟩ := lcover _ (rowProjection_valid hc 0) (by simpa [rowProjection,symbolCount] using sz0)
  obtain ⟨r,rs⟩ := rcover _ (rowProjection_valid hc 1) (by simpa [rowProjection,symbolCount] using sz1)
  have edge {x y : Word} {a b : Digit} (mx : x ∈ c ∧ firstSymbol x = a)
      (my : y ∈ c ∧ firstSymbol y = b) (neq : a ≠ b) : Compatible x y := by
    apply different hc mx.1 my.1
    intro e
    exact neq (mx.2.symm.trans ((congrArg firstSymbol e).trans my.2))
  have leftWord (x : Tail) (hx : left[l.val].testBit x.val = true) :=
    projection_words ((ls x).mp hx)
  have rightWord (y : Tail) (hy : right[r.val].testBit y.val = true) :=
    projection_words ((rs y).mp hy)
  let low := symbolSection c firstSymbol 2
  have lowWord (w : Word) (hw : w ∈ low) : w ∈ c ∧ firstSymbol w = 2 := by
    obtain ⟨hm,hd⟩ := List.mem_filter.mp hw
    exact ⟨hm,beq_iff_eq.mp hd⟩
  apply rejectsCore_sound (id := r) (low := low) (checks l) (allHit r) _
    (hc.sublist (List.filter_sublist ..)) sz2 (fun w hw => (lowWord w hw).2)
  · intro x hx w hw
    exact edge (leftWord x hx) (lowWord w hw) (by decide)
  · intro y hy w hw
    exact edge (rightWord y hy) (lowWord w hw) (by decide)
  · intro x hx
    exact tableHit r x (no_bad (fun y hy => edge (leftWord x hx) (rightWord y hy) (by decide)))

end EditCode.Double13
