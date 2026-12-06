import EditCode.Row12Search
import EditCode.Row12Groups

namespace EditCode.Row12
open Row12Groups (makeWord)
open Double13 (Tail word)

private theorem different {xs : List Word} (hc : ValidCode xs)
    {x y : Word} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) : Compatible x y := by
  induction xs with
  | nil => simp at hx
  | cons a tail ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hc
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      exact ha y ((List.mem_cons.mp hy).resolve_left hne.symm)
    · rcases List.mem_cons.mp hy with hy|hy
      · subst y; exact (ha x hx).symm
      · exact ih ht hx hy

private theorem head_word (i : Digit) (v : Tail) : firstSymbol (word i v) = i := by
  apply Fin.ext
  have := v.isLt
  simp only [word,firstSymbol,Fin.val_mk]
  omega

private theorem head_made (s : Digit) (u : Mid) : firstSymbol (makeWord s u) = 1 := by
  apply Fin.ext
  have := s.isLt
  have := u.isLt
  simp only [makeWord,firstSymbol,Fin.val_mk]
  change (243+81*s.val+u.val)/243 = 1
  omega

private theorem distinct_groups (g s : Digit) (ne : g ≠ s) (v u : Mid) :
    makeWord g v ≠ makeWord s u := by
  intro eq
  have z := congrArg Fin.val eq
  have := v.isLt
  have := u.isLt
  simp only [makeWord,Fin.val_mk] at z
  exact ne (Fin.ext (by omega))

theorem test_complete {xs : List Word} (hc : ValidCode xs) {core : Nat}
    (source : ∀ x : Tail, core.testBit x.val = true → word 0 x ∈ xs)
    (two : 12 ≤ symbolCount xs firstSymbol 1) (three : 11 ≤ symbolCount xs firstSymbol 2) :
    test core = true := by
  obtain ⟨q,ids,total,src⟩ := Row12Groups.complete hc two
  have inXs (s : Digit) (u : Mid) (hu : u ∈ entries q s (ids s).val) : makeWord s u ∈ xs :=
    src s u (by simpa only [entries_at q s _ (ids s).isLt] using hu)
  let pick : Selection q := ⟨fun s => (ids s).val, fun s => (ids s).isLt,
    fun g s ne u hu v hv => different hc (inXs g u hu) (inXs s v hv) (distinct_groups g s ne u v)⟩
  let b := symbolSection xs firstSymbol 2
  have bv : ValidCode b := hc.sublist (List.filter_sublist ..)
  have count : 11 ≤ b.length := three
  have base (w : Word) (hw : w ∈ xs) (row : firstSymbol w ≠ 0) :
      BitSearch.Has (Double13.meet (Double13.neighbors 0) 13 core BitSearch.whole) w := by
    apply Double13.meet_hit _ _ (BitSearch.in_whole w)
    intro x hit
    apply PackedAdj.Native.sound (different hc (source x hit) hw ?_)
    intro eq
    exact row (eq ▸ head_word 0 x)
  have cross (g : Digit) (u : Mid) (hu : u ∈ entries q g (pick.id g)) (w : Word) (hw : w ∈ b) :
      Compatible (makeWord g u) w := by
    have part := List.mem_filter.mp hw
    apply different hc (inXs g u hu) part.1
    intro e
    have hh : firstSymbol w = 2 := beq_iff_eq.mp part.2
    rw [← e,head_made] at hh
    contradiction
  obtain ⟨p,hp,eq⟩ := plan_of q total
  unfold test
  apply List.any_eq_true.mpr
  refine ⟨p,hp,?_⟩
  dsimp only
  subst q
  apply solve_complete pick bv count cross 3 (by decide)
  · intro s _
    simp only [Vector.getElem_ofFn]
    apply view_hit (ids s).val (ids s).isLt
    intro v hv
    apply base _ (src s v hv)
    simp [head_made]
  · intro w hw
    have part := List.mem_filter.mp hw
    have hh : firstSymbol w = 2 := beq_iff_eq.mp part.2
    exact BitSearch.in_inter (base w part.1 (by simp [hh])) (ResidualRows.has_row hh)

end EditCode.Row12
