import Nine.Packets
import Std.Data.HashMap

namespace Nine

private def hexDigit (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else none

private def hexNumber (s : String) : Option Nat := do
  guard (!s.isEmpty)
  s.toList.foldlM (fun n c => do return n * 16 + (← hexDigit c)) 0

private def readRow (line : String) : Option (Nat × Nat) := do
  let [first, second] := line.trimAscii.toString.splitOn " " | none
  return (← hexNumber first, ← hexNumber second)

/-- Index mask pairs by the actual totals of the first and second bag.
Only the resulting masks participate in the mathematical coverage check. -/
def readCertificate (m : Nat) (data : String) :
    Std.HashMap (Nat × Nat) (List (Nat × Nat)) :=
  (data.splitOn "\n").foldl (init := {}) fun table line =>
    match readRow line with
    | none => table
    | some row =>
      let p := bags m row.1 row.2
      let key := (p.1.sum, p.2.1.sum)
      table.insert key (row :: table.getD key [])

end Nine
