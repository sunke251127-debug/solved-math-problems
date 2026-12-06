import Ascent.BlockShapes

namespace Ascent.BlockInsertion

def Mark.prepend (a : Nat) (g : Mark) : Mark := {g with left := a::g.left}

def slots : List Nat → List Mark
  | [] => []
  | a::w => ⟨[],a,w,false⟩ :: ⟨[],a,w,true⟩ :: (slots w).map (Mark.prepend a)

theorem mem_slots (g : Mark) (w : List Nat) : g ∈ slots w ↔ g.parent = w := by
  induction w generalizing g with
  | nil => simp [slots,Mark.parent]
  | cons a w ih =>
    simp only [slots,List.mem_cons,List.mem_map]
    constructor
    · rintro (rfl|rfl|⟨v,hv,rfl⟩)
      · rfl
      · rfl
      · exact congrArg (List.cons a) ((ih v).mp hv)
    · cases g with
      | mk l b r d =>
        cases l with
        | nil =>
          intro he
          obtain ⟨rfl,rfl⟩ := List.cons.inj he
          cases d <;> simp
        | cons c l =>
          intro he
          obtain ⟨rfl,ht⟩ := List.cons.inj he
          exact Or.inr (Or.inr ⟨⟨l,b,r,d⟩,(ih _).mpr ht,rfl⟩)

theorem slots_nodup (w : List Nat) : (slots w).Nodup := by
  induction w with
  | nil => simp [slots]
  | cons a w ih =>
    have hi : Function.Injective (Mark.prepend a) := by
      rintro ⟨l,x,r,b⟩ ⟨l',x',r',b'⟩ h
      simpa [Mark.prepend] using h
    have hn (b : Bool) : Mark.mk [] a w b ∉ (slots w).map (Mark.prepend a) := by
      rintro h
      obtain ⟨u,_,hu⟩ := List.mem_map.mp h
      have := congrArg Mark.left hu
      simp [Mark.prepend] at this
    simp [slots,List.nodup_cons,hn,ih.map hi]

/-- The one extra ascent of an ordinary insertion occurs at a downward gap. -/
def Mark.gain (g : Mark) : Nat :=
  if g.double then 1 else
    match g.right with
    | [] => 0
    | y::_ => if g.pivot < y then 0 else 1

theorem Mark.child_length (g : Mark) :
    g.child.length = g.parent.length + (if g.double then 2 else 1) := by
  cases g with
  | mk l x r b => cases b <;> simp [Mark.parent,Mark.child,Mark.rawRight] <;> omega

theorem ascents_at (l : List Nat) (x : Nat) (s : List Nat) :
    ascents (l ++ x::s) = ascents (l++[x]) + risesFrom x s := by
  have split (v : List Nat) (a : Nat) :
      risesFrom a (v++x::s) = risesFrom a (v++[x]) + risesFrom x s := by
    induction v generalizing a with
    | nil => simp [risesFrom]
    | cons b v ih => simp [risesFrom,ih,Nat.add_assoc]
  cases l with
  | nil => simp [ascents,risesFrom]
  | cons a l => exact split l a

private theorem rises_succ (a : Nat) (s : List Nat) :
    risesFrom a.succ (s.map Nat.succ) = risesFrom a s := by
  induction s generalizing a with
  | nil => rfl
  | cons x s ih => simp [risesFrom,ih]

private theorem ascents_succ (w : List Nat) : ascents (w.map Nat.succ) = ascents w := by
  cases w <;> simp [ascents,rises_succ]

theorem Mark.child_ascents (g : Mark) : ascents g.child = ascents g.parent + g.gain := by
  have h := ascents_succ (g.left++[g.pivot])
  simp only [List.map_append,List.map_cons,List.map_nil] at h
  rw [Mark.child,ascents_at (g.left.map Nat.succ) g.pivot.succ _,h,
    Mark.parent,ascents_at g.left g.pivot g.right]
  cases g with
  | mk l a r d =>
    cases d <;> cases r with
    | nil => simp [Mark.rawRight,Mark.gain,risesFrom]
    | cons x r =>
      by_cases hl : a < x <;> simp [Mark.rawRight,Mark.gain,risesFrom,rises_succ,hl] <;> omega

/-- The lengths and ascent counts of children are accumulated from the three slot types. -/
def weight (keep rise double : Nat) (g : Mark) : Nat :=
  if g.double then double else if g.gain = 0 then keep else rise

private theorem rises_le_length (a : Nat) (w : List Nat) : risesFrom a w ≤ w.length := by
  induction w generalizing a with
  | nil => simp [risesFrom]
  | cons x w ih =>
    have := ih x
    simp only [risesFrom,List.length_cons]
    split <;> omega

theorem sum_slots (a : Nat) (w : List Nat) (keep rise double : Nat) :
    ((slots (a::w)).map (weight keep rise double)).sum =
      (risesFrom a w+1)*keep + (w.length-risesFrom a w)*rise + (w.length+1)*double := by
  have hsame (x : Nat) (u : List Mark) :
      (u.map (Mark.prepend x)).map (weight keep rise double) = u.map (weight keep rise double) := by
    simp [List.map_map,Function.comp_def,weight,Mark.prepend,Mark.gain]
  induction w generalizing a with
  | nil => simp [slots,weight,Mark.gain,risesFrom]
  | cons x w ih =>
    have hcount := rises_le_length x w
    rw [show slots (a::x::w) = ⟨[],a,x::w,false⟩ :: ⟨[],a,x::w,true⟩ ::
      (slots (x::w)).map (Mark.prepend a) by rfl]
    simp only [List.map_cons,List.sum_cons,hsame,ih]
    by_cases hx : a < x
    · have hsub : (x::w).length - risesFrom a (x::w) = w.length-risesFrom x w := by
        simp [risesFrom,hx]; omega
      rw [hsub]
      simp [weight,Mark.gain,hx,risesFrom,Nat.add_mul]
      omega
    · have hsub : (x::w).length - risesFrom a (x::w) = (w.length-risesFrom x w)+1 := by
        simp [risesFrom,hx]; omega
      rw [hsub]
      simp [weight,Mark.gain,hx,risesFrom,Nat.add_mul]
      omega

end Ascent.BlockInsertion
