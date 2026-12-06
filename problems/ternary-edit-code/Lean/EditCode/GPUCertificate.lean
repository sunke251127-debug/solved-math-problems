import EditCode.CatalogueForward

namespace EditCode.GPU
open CatalogueSearch (Slot Domains Problem restrict tighten)

structure Model (p : Problem) (todo : List Slot) (dom : Domains) where
  choice : Slot → Nat
  unique : todo.Nodup
  live : ∀ s ∈ todo, dom[s.val].testBit (choice s) = true
  cross : ∀ s ∈ todo, ∀ t ∈ todo, s ≠ t → ∀ w ∈ p.words s (choice s),
    (p.accepted w t).testBit (choice t) = true

def remaining (todo : List Slot) (s : Slot) := todo.filter (· != s)

private theorem fold_live (p : Problem) (s : Slot) (ws : List Word) (n i : Nat)
    (bit : n.testBit i = true) (h : ∀ w ∈ ws, (p.accepted w s).testBit i = true) :
    (ws.foldl (fun m w => m &&& p.accepted w s) n).testBit i = true := by
  induction ws generalizing n with
  | nil => exact bit
  | cons w ws ih =>
    apply ih
    · simp [bit,h w List.mem_cons_self]
    · exact fun v hv => h v (List.mem_cons_of_mem _ hv)

def Model.after {p : Problem} {todo : List Slot} {dom : Domains} (m : Model p todo dom)
    (s : Slot) (hs : s ∈ todo) :
    Model p (remaining todo s) (tighten p dom (remaining todo s) (p.words s (m.choice s))) where
  choice := m.choice
  unique := m.unique.filter _
  live := by
    intro t ht
    have mem := List.mem_filter.mp ht
    have ne : s ≠ t := Ne.symm (bne_iff_ne.mp mem.2)
    have flag : (remaining todo s).contains t = true := by simpa using ht
    simp only [tighten,Vector.getElem_ofFn,flag,if_true,restrict]
    exact fold_live _ _ _ _ _ (m.live t mem.1) (m.cross s hs t mem.1 ne)
  cross := fun x hx y hy => m.cross x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1

private theorem drop_lt (n : Nat) (hn : n ≠ 0) : BitCapacity.dropLow n < n := by
  have : n &&& (n-1) ≤ n-1 := Nat.and_le_right
  unfold BitCapacity.dropLow
  omega

private theorem preserve {n i : Nat} (hit : n.testBit i = true)
    (ne : CatalogueSearch.lowest n ≠ i) : (BitCapacity.dropLow n).testBit i = true := by
  cases eq : (BitCapacity.dropLow n).testBit i with
  | true => rfl
  | false =>
    have b : (n ^^^ BitCapacity.dropLow n).testBit i = true := by simp [Nat.testBit_xor,hit,eq]
    have nz : n ^^^ BitCapacity.dropLow n ≠ 0 := fun z => by simp [z] at b
    let j := CatalogueSearch.lowest n
    have other : (n ^^^ BitCapacity.dropLow n).testBit j = true := Nat.testBit_log2 nz
    have eqj : n.testBit j = true ∧ (BitCapacity.dropLow n).testBit j = false := by
      have equivalent : (n ^^^ BitCapacity.dropLow n).testBit j = true ↔
          n.testBit j = true ∧ (BitCapacity.dropLow n).testBit j = false := by
        simp only [BitCapacity.dropLow,Nat.testBit_xor,Nat.testBit_and]
        cases n.testBit j <;> cases (n-1).testBit j <;> decide
      exact equivalent.mp other
    exact False.elim (ne (BitCapacity.only_one eqj.1 hit eqj.2 eq))

/-- Read a child certificate for every set bit, in increasing index order. -/
def forest (next : Nat → Nat → Option Nat) (bits pos : Nat) : Option Nat :=
  if h : bits = 0 then some pos else do
    let stop ← next (CatalogueSearch.lowest bits) pos
    forest next (BitCapacity.dropLow bits) stop
termination_by bits
decreasing_by exact drop_lt _ h

theorem forest_reject (next : Nat → Nat → Option Nat) {bits i : Nat} (hit : bits.testBit i = true)
    (bad : ∀ pos, next i pos = none) (pos : Nat) : forest next bits pos = none := by
  induction bits using Nat.strongRecOn generalizing pos with
  | ind bits ih =>
    have nz : bits ≠ 0 := fun z => by simp [z] at hit
    rw [forest,dif_neg nz]
    by_cases eq : CatalogueSearch.lowest bits = i
    · simp [eq,bad]
    · cases hx : next (CatalogueSearch.lowest bits) pos with
      | none => rfl
      | some stop => exact ih _ (drop_lt _ nz) (preserve hit eq) stop

/-- Opcodes 0..8 choose a remaining cell; 9..17 certify an empty cell domain;
    opcode 18 asks Lean to check the remaining local search itself. -/
def parse (p : Problem) (bytes : ByteArray) : Nat → List Slot → Domains → Nat → Option Nat
  | 0, _, _, _ => none
  | f+1, todo, dom, pos => do
    let op ← (bytes[pos]?).map UInt8.toNat
    if small : op < 9 then
      let s : Slot := ⟨op,small⟩
      if !todo.contains s then none else
        let rest := remaining todo s
        forest (fun i => parse p bytes f rest (tighten p dom rest (p.words s i))) dom[s.val] (pos+1)
    else if op < 18 then
      let s := Fin.ofNat 9 (op-9)
      if todo.contains s && dom[s.val] == 0 then some (pos+1) else none
    else if op = 18 && !(CatalogueForward.solve p todo.length todo dom) then some (pos+1)
    else none

theorem parse_reject (p : Problem) (bytes : ByteArray) (fuel : Nat) {todo : List Slot} {dom : Domains}
    (m : Model p todo dom) (pos : Nat) : parse p bytes fuel todo dom pos = none := by
  induction fuel generalizing todo dom pos with
  | zero => rfl
  | succ fuel ih =>
    rw [parse]
    cases b : bytes[pos]? with
    | none => rfl
    | some z =>
      simp only [Option.map_some]
      dsimp only [Bind.bind,Option.bind]
      split
      next h =>
        let s : Slot := ⟨z.toNat,h⟩
        by_cases mem : s ∈ todo
        · have flag : todo.contains s = true := by simpa using mem
          simp only [show (⟨z.toNat,h⟩ : Slot) = s from rfl,flag,Bool.not_true,if_false]
          apply forest_reject _ (m.live s mem)
          exact fun q => ih (m.after s mem) q
        · have flag : todo.contains s = false := by simpa using mem
          simp [s] at flag
          simp [flag]
      next h =>
        split
        · let t := Fin.ofNat 9 (z.toNat-9)
          by_cases inside : t ∈ todo
          · have good := m.live t inside
            have nz : dom[t.val] ≠ 0 := fun e => by simp [e] at good
            simp [t] at nz
            simp [nz]
          · simp only [t] at inside
            simp [inside]
        · have yes := CatalogueSearch.solve_complete p m.choice todo.length m.unique m.live m.cross
          rw [CatalogueForward.eq_original] at yes
          simp [yes]

def window (bits lo hi : Nat) := (bits >>> lo) &&& ((1 <<< (hi - lo)) - 1)

theorem window_mem {bits lo hi i : Nat} (bit : bits.testBit i = true)
    (a : lo ≤ i) (b : i < hi) : (window bits lo hi).testBit (i-lo) = true := by
  have sum : lo + (i-lo) = i := by omega
  have lim : i-lo < hi-lo := by omega
  simp [window,Nat.testBit_shiftRight,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,sum,lim,
    show i-lo+lo = i by omega,bit]

def verify (p : Problem) (dom : Domains) (s : Slot) (lo hi : Nat) (bytes : ByteArray) : Bool :=
  let todo := List.finRange 9
  let rest := remaining todo s
  forest (fun j => parse p bytes 8 rest (tighten p dom rest (p.words s (lo+j))))
    (window dom[s.val] lo hi) 0 == some bytes.size

theorem verify_reject {p : Problem} {dom : Domains} {s : Slot} {lo hi : Nat} (bytes : ByteArray)
    (m : Model p (List.finRange 9) dom) (low : lo ≤ m.choice s) (high : m.choice s < hi) :
    verify p dom s lo hi bytes = false := by
  have hs : s ∈ List.finRange 9 := by simp
  have bit := window_mem (m.live s hs) low high
  have sum : lo+(m.choice s - lo) = m.choice s := by omega
  simp only [verify]
  rw [forest_reject _ bit (fun pos => by rw [sum]; exact parse_reject _ _ _ (m.after s hs) pos)]
  rfl

end EditCode.GPU
