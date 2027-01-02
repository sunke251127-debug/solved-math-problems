import SplitRadix

/-! Short distinct addresses for all monomials of total degree at most six. -/
namespace Screening.Split.Packet

/-- A bit mask of attainable indices, a disjointness test and a decoder.
The decoder is used by the proof, never by the coefficient checker. -/
structure Table where
  bits : ℕ
  ok : Bool
  read : ℕ → ℕ

def join (w : ℕ) (a b : Table) : Table :=
  ⟨a.bits ||| (b.bits <<< w),
   a.ok && b.ok && (a.bits &&& (b.bits <<< w)) == 0,
   fun i => if a.bits.testBit i then 7*a.read i else 1+b.read (i-w)⟩

def layer (w : ℕ) (t : ℕ → Table) : ℕ → Table
  | 0 => join w (t 0) ⟨0,true,fun _ => 0⟩
  | n+1 => join w (t (n+1)) (layer w t n)

def table : List ℕ → ℕ → Table
  | [] => fun _ => ⟨1,true,fun _ => 0⟩
  | w::v => layer w (table v)

def Entry (a : Table) (i j : ℕ) :=
  a.ok = true → a.bits.testBit i = true ∧ a.read i = j

variable {i j w k : ℕ} {a b : Table} {v : List ℕ}

theorem Entry.left (e : Entry a i j) : Entry (join w a b) i (7*j) := by
  intro h
  simp only [join,Bool.and_eq_true] at h
  obtain ⟨r,s⟩ := e h.1.1
  simp [join,r,s]

theorem Entry.right (e : Entry b i j) : Entry (join w a b) (w+i) (1+j) := by
  intro h
  simp only [join,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨r,s⟩ := e h.1.2
  have u : (b.bits <<< w).testBit (w+i) = true := by
    simp [Nat.testBit_shiftLeft,r]
  have t := congrArg (fun n : ℕ => n.testBit (w+i)) h.2
  have z : a.bits.testBit (w+i) = false := by
    simpa only [Nat.testBit_and,u,Bool.and_true,Nat.zero_testBit] using t
  simp only [join,Nat.testBit_or,u,z,Bool.false_or,Bool.false_eq_true,ite_false,
    Nat.add_sub_cancel_left,s,and_self]

theorem Entry.push (e : Entry (table v k) i j) (w a : ℕ) :
    Entry (table (w::v) (a+k)) (w*a+i) (a+7*j) := by
  induction a with
  | zero =>
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add,Nat.zero_add]
    cases k <;> exact e.left
  | succ a ih =>
    rw [Nat.succ_add,Nat.mul_succ,Nat.succ_add,show w*a+w+i=w+(w*a+i) by omega,
      show (a+7*j).succ=1+(a+7*j) by omega]
    exact ih.right

def weights : List ℕ := [1,10,34,162,573,1961]

theorem check_weights : (table weights 6).ok = true := by decide +kernel

def decode (i : ℕ) := (table weights 6).read i

def loc (a b c d e f : ℕ) := a+10*b+34*c+162*d+573*e+1961*f

theorem read_loc {a b c d e f : ℕ} (h : a+b+c+d+e+f ≤ 6) :
    decode (loc a b c d e f) = a+7*b+49*c+343*d+2401*e+16807*f := by
  let u := 6-(a+b+c+d+e+f)
  have m : Entry (table [] u) 0 0 := fun _ => ⟨by simp [table],rfl⟩
  have z := (((((m.push 1961 f).push 573 e).push 162 d).push 34 c).push 10 b).push 1 a
  rw [show a+(b+(c+(d+(e+(f+u)))))=6 by unfold u;omega,
      show 1*a+(10*b+(34*c+(162*d+(573*e+(1961*f+0)))) )=loc a b c d e f by unfold loc;omega] at z
  have eq := (z check_weights).2
  unfold decode weights
  rw [eq]
  omega

end Screening.Split.Packet
