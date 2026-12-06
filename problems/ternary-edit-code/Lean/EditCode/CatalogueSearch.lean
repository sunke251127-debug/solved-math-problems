import EditCode.BitCapacity
import EditCode.Model

namespace EditCode.CatalogueSearch

abbrev Slot := Fin 9
abbrev Domains := Vector Nat 9

/-- A domain element is the index of a complete clique of the required cell size. -/
structure Problem where
  words : Slot → Nat → List Word
  accepted : Word → Slot → Nat

def lowest (n : Nat) := (n ^^^ BitCapacity.dropLow n).log2

private theorem changed (n i : Nat) : (n ^^^ BitCapacity.dropLow n).testBit i = true ↔
    n.testBit i = true ∧ (BitCapacity.dropLow n).testBit i = false := by
  simp only [BitCapacity.dropLow,Nat.testBit_xor,Nat.testBit_and]
  cases n.testBit i <;> cases (n-1).testBit i <;> decide

private theorem preserves {n j : Nat} (bit : n.testBit j = true) (ne : lowest n ≠ j) :
    (BitCapacity.dropLow n).testBit j = true := by
  cases h : (BitCapacity.dropLow n).testBit j with
  | true => rfl
  | false =>
    have b := (changed n j).mpr ⟨bit,h⟩
    have pos : n ^^^ BitCapacity.dropLow n ≠ 0 := by intro e; simp [e] at b
    have low := (changed n _).mp (Nat.testBit_log2 pos)
    exact False.elim (ne (BitCapacity.only_one low.1 bit low.2 h))

private theorem drop_lt (n : Nat) (h : n ≠ 0) : BitCapacity.dropLow n < n := by
  have : (n &&& (n-1)) ≤ n-1 := Nat.and_le_right
  unfold BitCapacity.dropLow
  omega

/-- Visit indices of all set bits, from the least upwards. -/
def visit (f : Nat → Bool) (n : Nat) : Bool :=
  if h : n = 0 then false else f (lowest n) || visit f (BitCapacity.dropLow n)
termination_by n
decreasing_by exact drop_lt n h

theorem visit_complete (f : Nat → Bool) {n i : Nat} (hit : n.testBit i = true)
    (yes : f i = true) : visit f n = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have nz : n ≠ 0 := by intro eq; simp [eq] at hit
    rw [visit, dif_neg nz]
    simp only [Bool.or_eq_true]
    by_cases eq : lowest n = i
    · exact Or.inl (eq ▸ yes)
    · exact Or.inr (ih _ (drop_lt n nz) (preserves hit eq))

/-- Masks for parallel addition inside each 16-bit block. All four-letter
    catalogues have fewer than 32768 entries. Only the choice of order uses this score. -/
private def bands (s : Nat) : Nat := ((1 <<< 32768)-1) / ((1 <<< s)+1)
private def low1 := bands 1
private def low2 := bands 2
private def low4 := bands 4
private def low8 := bands 8

def weight (n : Nat) : Nat :=
  let a := n - ((n >>> 1) &&& low1)
  let b := (a &&& low2) + ((a >>> 2) &&& low2)
  let c := (b + (b >>> 4)) &&& low4
  let d := (c + (c >>> 8)) &&& low8
  d % 65535

def rank (dom : Domains) (todo : List Slot) : List Slot :=
  let scored := todo.map fun s => (weight dom[s.val],s)
  (scored.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

theorem rank_perm (dom : Domains) (todo : List Slot) : (rank dom todo).Perm todo := by
  unfold rank
  exact (List.mergeSort_perm _ _ |>.map Prod.snd).trans (by simp [Function.comp_def])

def restrict (prob : Problem) (dom : Domains) (s : Slot) (ws : List Word) : Nat :=
  ws.foldl (fun n w => n &&& prob.accepted w s) dom[s.val]

def tighten (prob : Problem) (dom : Domains) (rest : List Slot) (ws : List Word) : Domains :=
  Vector.ofFn fun s => if rest.contains s then restrict prob dom s ws else 0

private theorem restrict_hits (prob : Problem) (s : Slot) (ws : List Word) (n j : Nat)
    (hn : n.testBit j = true) (h : ∀ w ∈ ws, (prob.accepted w s).testBit j = true) :
    (ws.foldl (fun m w => m &&& prob.accepted w s) n).testBit j = true := by
  induction ws generalizing n with
  | nil => exact hn
  | cons w ws ih =>
    apply ih
    · simp [hn,h w List.mem_cons_self]
    · exact fun v hv => h v (List.mem_cons_of_mem _ hv)

def solve (prob : Problem) : Nat → List Slot → Domains → Bool
  | 0, _, _ => true
  | f+1, todo, dom =>
    if todo.any (fun s => dom[s.val] == 0) then false else
    match rank dom todo with
    | [] => true
    | s::rest => visit (fun j => solve prob f rest (tighten prob dom rest (prob.words s j))) dom[s.val]

theorem solve_complete (prob : Problem) (choice : Slot → Nat) {todo : List Slot} {dom : Domains}
    (f : Nat) (unique : todo.Nodup) (live : ∀ s ∈ todo, dom[s.val].testBit (choice s) = true)
    (cross : ∀ s ∈ todo, ∀ t ∈ todo, s ≠ t → ∀ w ∈ prob.words s (choice s),
      (prob.accepted w t).testBit (choice t) = true) : solve prob f todo dom = true := by
  induction f generalizing dom todo with
  | zero => rfl
  | succ f ih =>
    have ok : todo.any (fun s => dom[s.val] == 0) = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨s,hs,hz⟩ := List.any_eq_true.mp e
      have bit := live s hs
      simp [beq_iff_eq.mp hz] at bit
    have hp := rank_perm dom todo
    rw [solve,if_neg (by simp [ok])]
    cases eq : rank dom todo with
    | nil => rfl
    | cons s rest =>
      rw [eq] at hp
      have distinct := List.nodup_cons.mp (hp.nodup_iff.mpr unique)
      have ss := hp.mem_iff.mp List.mem_cons_self
      have sub : ∀ t ∈ rest, t ∈ todo := fun t ht => hp.mem_iff.mp (List.mem_cons_of_mem _ ht)
      apply visit_complete _ (live s ss)
      apply ih distinct.2
      · intro t ht
        have has : rest.contains t = true := by simpa using ht
        simp only [tighten,Vector.getElem_ofFn,has,if_true,restrict]
        exact restrict_hits prob t _ _ _ (live t (sub t ht))
          (cross s ss t (sub t ht) (fun e => distinct.1 (e ▸ ht)))
      · exact fun x hx y hy => cross x (sub x hx) y (sub y hy)

end EditCode.CatalogueSearch
