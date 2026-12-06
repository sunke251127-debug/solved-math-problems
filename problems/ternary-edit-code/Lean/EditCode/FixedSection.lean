import EditCode.CheapConflict

namespace EditCode.FixedSection

/-- A color class of a fractional coloring, with its integer weight. -/
structure Bag where
  weight : Nat
  words : List Word

def capacity : List Bag → Nat
  | [] => 0
  | b :: bs => b.weight + capacity bs

def credits : List Bag → Word → Nat
  | [], _ => 0
  | b :: bs, w => (if w ∈ b.words then b.weight else 0) + credits bs w

private def score (bs : List Bag) : List Word → Nat
  | [] => 0
  | w :: ws => credits bs w + score bs ws

private theorem pairwise_mem_ne {α : Type} {R : α → α → Prop}
    (sym : ∀ {x y}, R x y → R y x) {xs : List α} (h : xs.Pairwise R)
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) : R x y := by
  induction xs with
  | nil => simp at hx
  | cons u us ih =>
    obtain ⟨hu, ht⟩ := List.pairwise_cons.mp h
    by_cases hx0 : x = u
    · subst x
      exact hu _ ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))
    · have hxt := (List.mem_cons.mp hx).resolve_left hx0
      by_cases hy0 : y = u
      · subst y
        exact sym (hu _ hxt)
      · exact ih ht hxt ((List.mem_cons.mp hy).resolve_left hy0)

private theorem score_cons (b : Bag) (bs : List Bag) (c : List Word) :
    score (b :: bs) c = b.weight * (c.filter b.words.contains).length + score bs c := by
  induction c with
  | nil => simp [score]
  | cons x xs ih =>
    by_cases hx : x ∈ b.words
    · simp [score, credits, hx, ih, Nat.mul_add] <;> omega
    · simp [score, credits, hx, ih] <;> omega

private theorem score_nil (c : List Word) : score [] c = 0 := by
  induction c <;> simp_all [score, credits]

private theorem bag_hits_le_one (c : List Word) (hc : ValidCode c) (b : Bag)
    (hb : b.words.Pairwise (fun x y => fastDistance x y < 3)) :
    (c.filter b.words.contains).length ≤ 1 := by
  suffices aux : ∀ hit : List Word, hit.Pairwise Compatible →
      (∀ w ∈ hit, w ∈ b.words) → hit.length ≤ 1 by
    exact aux _ (List.Pairwise.filter _ hc)
      (fun _ hw => List.contains_iff_mem.mp (List.mem_filter.mp hw).2)
  intro hit
  cases hit with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      intro hrel hm
      have hxy := (List.pairwise_cons.mp hrel).1 y List.mem_cons_self
      have hne : x ≠ y := by
        intro he
        subst y
        simp [Compatible, distance] at hxy
      have hbad := pairwise_mem_ne (R := fun x y => fastDistance x y < 3)
        (by intro a b h; simpa only [fastDistance_eq, distance_comm b a] using h) hb
        (hm x List.mem_cons_self) (hm y (by simp)) hne
      change fastDistance x y < 3 at hbad
      rw [fastDistance_eq] at hbad
      exact False.elim (Nat.not_lt_of_ge hxy hbad)

private theorem score_upper (bs : List Bag) (c : List Word) (hc : ValidCode c)
    (hbs : ∀ b ∈ bs, b.words.Pairwise (fun x y => fastDistance x y < 3)) :
    score bs c ≤ capacity bs := by
  induction bs with
  | nil => simp [score_nil, capacity]
  | cons b bs ih =>
    have one := bag_hits_le_one c hc b (hbs b List.mem_cons_self)
    have lim := Nat.mul_le_mul_left b.weight one
    have rest := ih (fun z hz => hbs z (List.mem_cons_of_mem _ hz))
    rw [score_cons, capacity]
    simpa only [Nat.mul_one] using Nat.add_le_add lim rest

private theorem score_lower (bs : List Bag) (c : List Word) (d : Nat)
    (h : ∀ w ∈ c, d ≤ credits bs w) : d * c.length ≤ score bs c := by
  induction c with
  | nil => simp [score]
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.length_cons, Nat.mul_succ, score]
    omega

/-- A packed collection of incompatible color classes bounds every valid code
    containing `core`. Words outside the cover have a checked blocker in the core. -/
theorem upper_of_cover (core : List Word) (bs : List Bag) (d k : Nat)
    (hcapacity : capacity bs < d * (k+1))
    (hbs : ∀ b ∈ bs, b.words.Pairwise (fun x y => fastDistance x y < 3))
    (hcovers : ∀ w : Word, d ≤ credits bs w ∨ ∃ a ∈ core, a ≠ w ∧ fastDistance a w < 3)
    {c : List Word} (hc : ValidCode c) (hcore : ∀ a ∈ core, a ∈ c) : c.length ≤ k := by
  have need := score_lower bs c d (by
    intro w hw
    rcases hcovers w with h | ⟨a, ha, hne, hbad⟩
    · exact h
    · have good := pairwise_mem_ne (R := Compatible) Compatible.symm hc (hcore a ha) hw hne
      rw [fastDistance_eq] at hbad
      exact False.elim (Nat.not_lt_of_ge good hbad))
  have lim := score_upper bs c hc hbs
  apply Nat.le_of_not_gt
  intro bad
  have hmul := Nat.mul_le_mul_left d (show k+1 ≤ c.length by omega)
  omega

/-- The entry (w,a) either points to an incompatible member of the fixed
    core, or points to itself and checks the listed coloring credits. -/
def checkEntry (core except : List Word) (bs : List Bag) (d : Nat)
    (e : Word × Word) : Bool :=
  let (w, a) := e
  except.contains w || (if w = a then decide (d ≤ credits bs w)
    else core.contains a && close a w)

theorem upper_of_table (core except : List Word) (bs : List Bag) (d k : Nat)
    (blocks : List (List (Word × Word)))
    (domain : blocks.flatten.map Prod.fst = List.finRange 729)
    (checks : ∀ block ∈ blocks, block.all (checkEntry core except bs d) = true)
    (hbs : ∀ b ∈ bs, b.words.Pairwise (fun x y => close x y = true))
    (hcapacity : capacity bs < d * (k + 1))
    {c : List Word} (hc : ValidCode c) (hcore : ∀ a ∈ core, a ∈ c)
    (hexcept : ∀ a ∈ except, a ∉ c) : c.length ≤ k := by
  have need := score_lower bs c d (by
    intro w hw
    have hin : w ∈ blocks.flatten.map Prod.fst := by rw [domain]; simp
    obtain ⟨⟨w',a⟩, he, heq⟩ := List.mem_map.mp hin
    change w' = w at heq
    subst w'
    obtain ⟨block, hb, he⟩ := List.mem_flatten.mp he
    have ok := List.all_eq_true.mp (checks block hb) _ he
    have hout : w ∉ except := fun h => hexcept _ h hw
    simp only [checkEntry, List.contains_iff_mem, Bool.or_eq_true] at ok
    rcases ok with h | h
    · exact False.elim (hout h)
    · by_cases hew : w = a
      · simpa [hew] using h
      · simp [hew] at h
        have good := pairwise_mem_ne (R := Compatible) Compatible.symm hc (hcore _ h.1) hw
          (Ne.symm hew)
        have bad := close_sound h.2
        rw [fastDistance_eq] at bad
        exact False.elim (Nat.not_lt_of_ge good bad))
  have lim := score_upper bs c hc
    (fun b hb => List.Pairwise.imp (fun h => close_sound h) (hbs _ hb))
  apply Nat.le_of_not_gt
  intro bad
  have hmul := Nat.mul_le_mul_left d (show k+1 ≤ c.length by omega)
  omega

end EditCode.FixedSection
