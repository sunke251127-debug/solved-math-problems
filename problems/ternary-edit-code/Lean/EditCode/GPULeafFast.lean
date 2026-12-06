import EditCode.GPUCertificate

namespace EditCode.GPU.LeafFast

open CatalogueSearch (Slot Domains Problem restrict tighten)

/-- A terminal opcode uses just one domain from the new state. -/
def child (p : Problem) (bytes : ByteArray) (fuel : Nat) (todo : List Slot)
    (dom : Domains) (ws : List Word) (next : Domains → Nat → Option Nat) (pos : Nat) :
    Option Nat := do
  if fuel = 0 then none else
    let op ← (bytes[pos]?).map UInt8.toNat
    if 9 ≤ op && op < 18 then
      let t : Slot := Fin.ofNat 9 (op-9)
      if todo.contains t && restrict p dom t ws == 0 then some (pos+1) else none
    else next (tighten p dom todo ws) pos

theorem child_eq (p : Problem) (bytes : ByteArray) (fuel : Nat) (todo : List Slot)
    (dom : Domains) (ws : List Word) (next : Domains → Nat → Option Nat)
    (hn : ∀ d pos, next d pos = GPU.parse p bytes fuel todo d pos) (pos : Nat) :
    child p bytes fuel todo dom ws next pos =
      GPU.parse p bytes fuel todo (tighten p dom todo ws) pos := by
  cases fuel with
  | zero => simp [child, GPU.parse]
  | succ f =>
    cases h : bytes[pos]? with
    | none => simp [child,GPU.parse,h]
    | some b =>
      by_cases low : b.toNat < 9
      · simp [child,h,show ¬ 9 ≤ b.toNat by omega,hn]
      · by_cases high : b.toNat < 18
        · by_cases mem : Fin.ofNat 9 (b.toNat-9) ∈ todo <;>
            simp [Fin.ofNat] at mem <;>
            simp [child,GPU.parse,h,low,high,show 9 ≤ b.toNat by omega, tighten,Fin.ofNat,mem]
        · simp [child,h,high,hn]

def parse (p : Problem) (bytes : ByteArray) : Nat → List Slot → Domains → Nat → Option Nat
  | 0, _, _, _ => none
  | f+1, todo, dom, pos => do
    let op ← (bytes[pos]?).map UInt8.toNat
    if small : op < 9 then
      let s : Slot := ⟨op,small⟩
      if !todo.contains s then none else
        let rest := remaining todo s
        forest (fun i => child p bytes f rest dom (p.words s i)
          (parse p bytes f rest)) dom[s.val] (pos+1)
    else if op < 18 then
      let s := Fin.ofNat 9 (op-9)
      if todo.contains s && dom[s.val] == 0 then some (pos+1) else none
    else if op = 18 && !(CatalogueForward.solve p todo.length todo dom) then some (pos+1)
    else none

theorem parse_eq (p : Problem) (bytes : ByteArray) (fuel : Nat) (todo : List Slot)
    (dom : Domains) (pos : Nat) :
    parse p bytes fuel todo dom pos = GPU.parse p bytes fuel todo dom pos := by
  induction fuel generalizing todo dom pos with
  | zero => rfl
  | succ f ih =>
    have he (s : Slot) (i : Nat) :
        child p bytes f (remaining todo s) dom (p.words s i) (parse p bytes f (remaining todo s)) =
        GPU.parse p bytes f (remaining todo s) (tighten p dom (remaining todo s) (p.words s i)) :=
      funext (child_eq p bytes f (remaining todo s) dom (p.words s i)
        (parse p bytes f (remaining todo s)) (ih (remaining todo s)))
    simp only [parse,GPU.parse,he]

def verify (p : Problem) (dom : Domains) (s : Slot) (lo hi : Nat) (bytes : ByteArray) : Bool :=
  let rest := remaining (List.finRange 9) s
  forest (fun j => child p bytes 8 rest dom (p.words s (lo+j)) (parse p bytes 8 rest))
    (window dom[s.val] lo hi) 0 == some bytes.size

theorem verify_eq (p : Problem) (dom : Domains) (s : Slot) (lo hi : Nat) (bytes : ByteArray) :
    verify p dom s lo hi bytes = GPU.verify p dom s lo hi bytes := by
  let rest := remaining (List.finRange 9) s
  have he (j : Nat) :
      child p bytes 8 rest dom (p.words s (lo+j)) (parse p bytes 8 rest) =
      GPU.parse p bytes 8 rest (tighten p dom rest (p.words s (lo+j))) :=
    funext (child_eq p bytes 8 rest dom (p.words s (lo+j))
      (parse p bytes 8 rest) (parse_eq p bytes 8 rest))
  simp only [verify, GPU.verify, ← show rest = remaining (List.finRange 9) s from rfl, he]

end EditCode.GPU.LeafFast
