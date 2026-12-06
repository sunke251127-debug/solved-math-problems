import EditCode.FastChoose

namespace EditCode.MatrixBits

open MatrixSearch (Cell cell group allCells)
open BitSearch (Has in_inter)

def cellTable : Vector (Vector Nat 3) 3 :=
  Vector.ofFn fun i => Vector.ofFn fun j => BitSearch.mask (fun w => cell w == (i,j))
def cellMask (t : Cell) : Nat := cellTable[t.1.val][t.2.val]
theorem in_cellMask (w : Word) : Has (cellMask (cell w)) w := by
  simpa only [cellMask,cellTable,Vector.getElem_ofFn] using
    BitSearch.in_mask (fun x => cell x == cell w) (w := w) (by simp)

abbrev Quotas := Cell → Nat
abbrev Covered (c : List Word) (todo : List Cell) (n : Nat) :=
  ∀ w ∈ c, cell w ∈ todo → Has n w
abbrev Fits (c : List Word) (todo : List Cell) (q : Quotas) :=
  ∀ t ∈ todo, q t ≤ (group c t).length

private theorem related {c : List Word} (hc : ValidCode c) {a b : Word}
    (ha : a ∈ c) (hb : b ∈ c) (hne : a ≠ b) : Compatible a b := by
  induction c with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hc
    by_cases he : a = x
    · subst a
      exact hx _ ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
    · have hat := (List.mem_cons.mp ha).resolve_left he
      by_cases hf : b = x
      · subst b
        exact (hx _ hat).symm
      · exact ih ht hat ((List.mem_cons.mp hb).resolve_left hf)

def pick (q : Quotas) (t : Cell) (n : Nat) (finish : Nat → Bool) : Bool :=
  FastChoose.choose finish 82 (q t) (n &&& cellMask t) n

theorem pick_complete {q : Quotas} {t : Cell} {ts : List Cell} {n : Nat}
    {finish : Nat → Bool} {c : List Word} (hc : ValidCode c) (hne : t ∉ ts)
    (hin : Covered c (t::ts) n) (hk : q t ≤ (group c t).length)
    (done : ∀ us, Covered c ts us → finish us = true) : pick q t n finish = true := by
  let B := c.filter (fun w => ts.contains (cell w))
  apply FastChoose.complete finish
    (A := group c t) (B := B) (hc.sublist (List.filter_sublist ..)) _ hk
  · intro a ha b hb
    obtain ⟨hca,ea⟩ := List.mem_filter.mp ha
    obtain ⟨hcb,eb⟩ := List.mem_filter.mp hb
    have heq : cell a = t := beq_iff_eq.mp ea
    have hb' : cell b ∈ ts := by simpa using eb
    apply related hc hca hcb
    rintro rfl
    exact hne (heq ▸ hb')
  · intro y hy
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hy
    exact hin y h1 (List.mem_cons_of_mem _ (by simpa using h2))
  · intro us hs
    exact done us (fun w hw ht => hs w (List.mem_filter.mpr ⟨hw,by simpa using ht⟩))
  · intro x hx
    obtain ⟨hm,he⟩ := List.mem_filter.mp hx
    have e : cell x = t := beq_iff_eq.mp he
    exact in_inter (hin x hm (List.mem_cons.mpr (.inl e))) (e ▸ in_cellMask x)

/-- Capped counts affect branch order only. -/
def options : Nat → Nat → Nat → Nat → Nat
  | _, _, _, 0 => 0
  | _, 0, _, _+1 => 1
  | 0, _+1, _, _+1 => 0
  | f+1, k+1, p, cap+1 =>
    if !BitCapacity.enough (k+1) p then 0 else
      let rest := BitCapacity.dropLow p
      let n := options f k (rest &&& PackedAdj.adj (FastChoose.pivot p)) (cap+1)
      n + options f (k+1) rest (cap+1-n)

def rank (q : Quotas) (n : Nat) (todo : List Cell) : List Cell :=
  let scores := todo.map fun t =>
    (options 82 (q t) (n &&& cellMask t) 64 * 16 + (9 - q t),t)
  (scores.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

theorem rank_perm (q : Quotas) (n : Nat) (todo : List Cell) : (rank q n todo).Perm todo := by
  unfold rank
  exact (List.mergeSort_perm _ _ |>.map Prod.snd).trans (by simp [Function.comp_def])

def lineTest (q : Quotas) : List Cell → Nat → Bool
  | [], _ => true
  | t::ts, n => pick q t n (lineTest q ts)

theorem line_complete {q : Quotas} {ts : List Cell} {n : Nat} {c : List Word}
    (hc : ValidCode c) (hd : ts.Nodup) (hi : Covered c ts n) (hq : Fits c ts q) :
    lineTest q ts n = true := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    have hh := List.nodup_cons.mp hd
    apply pick_complete hc hh.1 hi (hq _ List.mem_cons_self)
    exact fun us hu => ih hh.2 hu (fun v hv => hq v (List.mem_cons_of_mem _ hv))

def lines (todo : List Cell) : List (List Cell) :=
  (List.finRange 3).flatMap fun i => [todo.filter (fun t => t.1 == i),todo.filter (fun t => t.2 == i)]

theorem lines_sub {ts bs : List Cell} (hm : bs ∈ lines ts) : bs.Sublist ts := by
  simp only [lines,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hm
  obtain ⟨_,_,h|h⟩ := hm <;> subst bs <;> apply List.filter_sublist

def checkLines (q : Quotas) (ts : List Cell) (n : Nat) : Bool :=
  (lines ts).all fun bs =>
    let check := bs.length == 2 || (bs.length == 3 && ts.length ≤ 7 &&
      !BitCapacity.enough 86 (n &&& bs.foldl (fun a b => a ||| cellMask b) 0))
    if check then lineTest q bs n else true

def fill (q : Quotas) : Nat → List Cell → Nat → Bool
  | 0, _, _ => true
  | f+1, todo, n =>
    match rank q n todo with
    | [] => true
    | t::ts => checkLines q (t::ts) n && pick q t n (fill q f ts)

theorem fill_complete {q : Quotas} {ts : List Cell} {f n : Nat} {c : List Word}
    (hc : ValidCode c) (hd : ts.Nodup) (hi : Covered c ts n) (hq : Fits c ts q) :
    fill q f ts n = true := by
  induction f generalizing ts n with
  | zero => rfl
  | succ f ih =>
    have hp := rank_perm q n ts
    cases he : rank q n ts with
    | nil => simp [fill,he]
    | cons a as =>
      rw [he] at hp
      have hd' := hp.nodup_iff.mpr hd
      have hi' : Covered c (a::as) n := fun w hw h => hi w hw (hp.mem_iff.mp h)
      have hq' : Fits c (a::as) q := fun t h => hq t (hp.mem_iff.mp h)
      simp only [fill,he,Bool.and_eq_true]
      constructor
      · apply List.all_eq_true.mpr
        intro bs hb
        dsimp only
        split
        · have hs := lines_sub hb
          exact line_complete hc (hd'.sublist hs) (fun w hw h => hi' w hw (hs.subset h))
            (fun t h => hq' t (hs.subset h))
        · rfl
      · obtain ⟨hne,hds⟩ := List.nodup_cons.mp hd'
        apply pick_complete hc hne hi' (hq' _ List.mem_cons_self)
        exact fun us hu => ih hds hu (fun t h => hq' t (List.mem_cons_of_mem _ h))

def test (m : Matrix3) := fill (fun t => m t.1 t.2) 9 allCells BitSearch.whole

theorem excludes {m : Matrix3} (h : test m = false) {c : List Word} (hc : ValidCode c) :
    endMatrix c ≠ m := by
  rintro rfl
  have yes : test (endMatrix c) = true :=
    fill_complete hc (by decide) (fun w _ _ => BitSearch.in_whole w)
      (fun t _ => by rw [MatrixSearch.group_length]; exact Nat.le_refl _)
  simp [h] at yes

end EditCode.MatrixBits
