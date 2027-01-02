import SplitPacket

/-! The two coordinate changes and their surjectivity on the indicated regions. -/
namespace Screening.Split.Packet

inductive Ix | a | b | c | d | e | f
  deriving DecidableEq

abbrev Env (α : Type) := Ix → α

def inputs : Env Poly
  | .a => atom 1
  | .b => atom 10
  | .c => atom 34
  | .d => atom 162
  | .e => atom 573
  | .f => atom 1961

def model (x : Env ℕ) : Six ℕ := ⟨x .a,x .b,x .c,x .d,x .e,x .f⟩

def Link (p : Six ℕ) (P : Env Poly) (x : Env ℕ) :=
  ∀ i, Eval p (P i) (x i)

theorem linked (x : Env ℕ) : Link (model x) inputs x := by
  intro i
  cases i
  · have s : Small 1 1 := ⟨1,0,0,0,0,0,rfl,by decide⟩
    have t := atom_eval (model x) s
    have a := word_read (model x) (a:=1) (b:=0) (c:=0) (d:=0) (e:=0) (f:=0) (by decide)
    change word (model x) 1 = _ at a
    rw [a] at t
    simpa [inputs,model] using t
  · have s : Small 1 10 := ⟨0,1,0,0,0,0,rfl,by decide⟩
    have t := atom_eval (model x) s
    have a := word_read (model x) (a:=0) (b:=1) (c:=0) (d:=0) (e:=0) (f:=0) (by decide)
    change word (model x) 10 = _ at a
    rw [a] at t
    simpa [inputs,model] using t
  · have s : Small 1 34 := ⟨0,0,1,0,0,0,rfl,by decide⟩
    have t := atom_eval (model x) s
    have a := word_read (model x) (a:=0) (b:=0) (c:=1) (d:=0) (e:=0) (f:=0) (by decide)
    change word (model x) 34 = _ at a
    rw [a] at t
    simpa [inputs,model] using t
  · have s : Small 1 162 := ⟨0,0,0,1,0,0,rfl,by decide⟩
    have t := atom_eval (model x) s
    have a := word_read (model x) (a:=0) (b:=0) (c:=0) (d:=1) (e:=0) (f:=0) (by decide)
    change word (model x) 162 = _ at a
    rw [a] at t
    simpa [inputs,model] using t
  · have s : Small 1 573 := ⟨0,0,0,0,1,0,rfl,by decide⟩
    have t := atom_eval (model x) s
    have a := word_read (model x) (a:=0) (b:=0) (c:=0) (d:=0) (e:=1) (f:=0) (by decide)
    change word (model x) 573 = _ at a
    rw [a] at t
    simpa [inputs,model] using t
  · have s : Small 1 1961 := ⟨0,0,0,0,0,1,rfl,by decide⟩
    have t := atom_eval (model x) s
    have a := word_read (model x) (a:=0) (b:=0) (c:=0) (d:=0) (e:=0) (f:=1) (by decide)
    change word (model x) 1961 = _ at a
    rw [a] at t
    simpa [inputs,model] using t

/-- Insert a zero and compact the remaining coordinates. -/
def plug {α : Type} (z : α) (p : Env α) : Ix → Env α
  | .a => fun
    | .a => z | .b => p .a | .c => p .b | .d => p .c | .e => p .d | .f => p .e
  | .b => fun
    | .a => p .a | .b => z | .c => p .b | .d => p .c | .e => p .d | .f => p .e
  | .c => fun
    | .a => p .a | .b => p .b | .c => z | .d => p .c | .e => p .d | .f => p .e
  | .d => fun
    | .a => p .a | .b => p .b | .c => p .c | .d => z | .e => p .d | .f => p .e
  | .e => fun
    | .a => p .a | .b => p .b | .c => p .c | .d => p .d | .e => z | .f => p .e
  | .f => fun
    | .a => p .a | .b => p .b | .c => p .c | .d => p .d | .e => p .e | .f => z

def omitAt {α : Type} (z : α) (p : Env α) : Ix → Env α
  | .a => fun
    | .a => p .b | .b => p .c | .c => p .d | .d => p .e | .e => p .f | .f => z
  | .b => fun
    | .a => p .a | .b => p .c | .c => p .d | .d => p .e | .e => p .f | .f => z
  | .c => fun
    | .a => p .a | .b => p .b | .c => p .d | .d => p .e | .e => p .f | .f => z
  | .d => fun
    | .a => p .a | .b => p .b | .c => p .c | .d => p .e | .e => p .f | .f => z
  | .e => fun
    | .a => p .a | .b => p .b | .c => p .c | .d => p .d | .e => p .f | .f => z
  | .f => fun
    | .a => p .a | .b => p .b | .c => p .c | .d => p .d | .e => p .e | .f => z

def put {α : Type} (p : Env α) (i : Ix) (a : α) : Env α :=
  fun j => if j=i then a else p j

def inc {α : Type} [Add α] (one : α) (p : Env α) (i : Ix) :=
  put p i (p i+one)

def bump {α : Type} [Add α] (s : α) (p : Env α) (i j : Ix) :=
  put p i (p i+p j+s)

theorem plug_back {x : Env ℕ} {i : Ix} (h : x i=0) :
    plug 0 (omitAt 0 x i) i=x := by
  funext j
  cases i <;> cases j <;> simp_all [plug,omitAt]

theorem inc_back {x : Env ℕ} {i : Ix} (h : x i ≠ 0) :
    inc 1 (put x i (x i-1)) i=x := by
  funext j
  by_cases hj : j=i
  · subst j
    simp only [inc,put,if_true]
    omega
  simp [inc,put,hj]

theorem bump_back {x : Env ℕ} {i j : Ix} {s : ℕ}
    (ne : i ≠ j) (h : x j+s ≤ x i) :
    bump s (put x i (x i-(x j+s))) i j=x := by
  funext k
  by_cases eq : k=i
  · subst k
    simp [bump,put,Ne.symm ne]
    omega
  simp [bump,put,eq]

variable {p : Six ℕ} {P : Env Poly} {x : Env ℕ}

theorem Link.plugged (e : Link p P x) (i : Ix) :
    Link p (plug 0 P i) (plug 0 x i) := by
  intro j
  cases i <;> cases j <;> first | exact number_eval p 0 | exact e .a | exact e .b | exact e .c | exact e .d | exact e .e

theorem Link.increased (e : Link p P x) (i : Ix) :
    Link p (inc 1 P i) (inc 1 x i) := by
  intro j
  by_cases hj : j=i
  · subst j
    simp only [inc,put,if_true,Nat.cast_add]
    exact (e i).plus (number_eval p 1)
  simp only [inc,put,if_neg hj]
  exact e j

theorem Link.bumped (e : Link p P x) (i j : Ix) (s : ℕ) :
    Link p (bump (number s) P i j) (bump s x i j) := by
  intro k
  by_cases hk : k=i
  · subst k
    simp only [bump,put,if_true,Nat.cast_add]
    exact ((e i).plus (e j)).plus (number_eval p s)
  simp only [bump,put,if_neg hk]
  exact e k

end Screening.Split.Packet
