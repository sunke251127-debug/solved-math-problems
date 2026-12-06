import EditCode.Anchored
import EditCode.Color
import EditCode.Reduction

namespace EditCode.MatrixSearch

abbrev Cell := Digit × Digit
def cell (w : Word) : Cell := (firstSymbol w, lastSymbol w)
def group (xs : List Word) (t : Cell) := xs.filter (fun w => cell w == t)
def allCells : List Cell := (List.finRange 3).flatMap fun i => (List.finRange 3).map (i, ·)

theorem group_length (xs : List Word) (t : Cell) :
    (group xs t).length = endMatrix xs t.1 t.2 := by
  congr 1
  unfold symbolSection
  rw [List.filter_filter]
  apply List.filter_congr
  intro w _
  rcases t with ⟨i,j⟩
  simp [cell, Bool.and_comm, BEq.beq]

def matrix : Vector (Vector Bool 729) 729 :=
  Vector.ofFn fun a => Vector.ofFn fun b => decide (3 ≤ fastDistance a b)
def edge (a b : Word) : Bool := matrix[a.val][b.val]
theorem edge_spec (a b : Word) : edge a b = true ↔ Compatible a b := by
  simp [edge,matrix,fastDistance_eq,Compatible]
theorem edge_symm {a b : Word} (h : edge a b = true) : edge b a = true :=
  (edge_spec b a).mpr ((edge_spec a b).mp h).symm
theorem edge_irrefl (v : Word) : edge v v = false := by
  apply Bool.eq_false_iff.mpr
  simp [edge_spec,Compatible,distance]

private theorem distinct_compatible {c : List Word} (hc : ValidCode c)
    {a b : Word} (ha : a ∈ c) (hb : b ∈ c) (hne : a ≠ b) : Compatible a b := by
  induction c with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hc
    rcases List.mem_cons.mp ha with ha|ha
    · subst a
      exact hx _ ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
    · rcases List.mem_cons.mp hb with hb|hb
      · subst b; exact (hx _ ha).symm
      · exact ih ht ha hb

/-- Stop counting when the cap is reached. Only the search order depends on
    this estimate; none of the logical cuts use it. -/
def estimate : Nat → Nat → List Word → Nat → Nat
  | _, _, _, 0 => 0
  | _, 0, _, _+1 => 1
  | 0, _+1, _, _+1 => 0
  | _+1, _+1, [], _+1 => 0
  | f+1, k+1, x::xs, cap+1 =>
    if xs.length < k then 0 else
      let n := estimate f k (xs.filter (edge x)) (cap+1)
      n + estimate f (k+1) xs (cap+1-n)

def ranked (q : Cell → Nat) (common : List Word) (todo : List Cell) : List Cell :=
  let scored := todo.map fun t =>
    let p := group common t
    (estimate p.length (q t) p 48,t)
  (scored.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

theorem ranked_perm (q : Cell → Nat) (common : List Word) (todo : List Cell) :
    (ranked q common todo).Perm todo := by
  unfold ranked
  exact (List.mergeSort_perm _ _ |>.map Prod.snd).trans (by simp [Function.comp_def])

/-- Try all compatible choices in the first ranked cell, then intersect the
    remaining choices with the neighbors of every selected word. -/
def feasible (q : Cell → Nat) : Nat → List Cell → List Word → Bool
  | 0, todo, _ => todo.isEmpty
  | f+1, todo, common =>
    match ranked q common todo with
    | [] => true
    | t::ts =>
      let p := group common t
      Anchored.search edge (feasible q f ts) p.length (q t) p common

theorem feasible_complete (q : Cell → Nat) {todo : List Cell} {common c : List Word}
    {f : Nat} (hf : todo.length ≤ f) (hd : todo.Nodup) (hc : ValidCode c)
    (hin : ∀ x ∈ c, x ∈ common)
    (hq : ∀ t ∈ todo, q t ≤ (group c t).length) :
    feasible q f todo common = true := by
  induction f generalizing todo common c with
  | zero =>
    have ht : todo = [] := List.length_eq_zero_iff.mp (by omega)
    simp [feasible,ht]
  | succ f ih =>
    have hp := ranked_perm q common todo
    cases he : ranked q common todo with
    | nil => simp [feasible,he]
    | cons t ts =>
      rw [he] at hp
      have hs := List.nodup_cons.mp (hp.nodup_iff.mpr hd)
      have hlen := hp.length_eq
      simp only [List.length_cons] at hlen
      let A := group c t
      let B := c.filter (fun w => cell w != t)
      have ha : ValidCode A := hc.sublist (List.filter_sublist ..)
      have hb : ValidCode B := hc.sublist (List.filter_sublist ..)
      simp only [feasible,he]
      apply Anchored.complete edge _ edge_symm edge_irrefl (Nat.le_refl _)
        (A := A) (B := B) (ha.imp (fun {x y} h => (edge_spec x y).mpr h))
      · intro x hx
        have hx' := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨hin x hx'.1,hx'.2⟩
      · exact hq t (hp.mem_iff.mp List.mem_cons_self)
      · intro x hx y hy
        have a := List.mem_filter.mp hx
        have b := List.mem_filter.mp hy
        apply (edge_spec x y).mpr (distinct_compatible hc a.1 b.1 ?_)
        intro h
        subst y
        simp_all [A,B,group]
      · intro y hy; exact hin y (List.mem_filter.mp hy).1
      · intro us hsub
        apply ih (by omega) hs.2 hb hsub
        intro v hv
        have hne : v ≠ t := by intro h; exact hs.1 (h ▸ hv)
        have same : group B v = group c v := by
          unfold B group
          rw [List.filter_filter]
          apply List.filter_congr
          intro w _
          by_cases h : cell w = v <;> simp_all
        rw [same]
        exact hq v (hp.mem_iff.mp (List.mem_cons_of_mem _ hv))

def profileTest (m : Matrix3) : Bool :=
  feasible (fun t => m t.1 t.2) 9 allCells (List.finRange 729)

theorem excludes {m : Matrix3} (checked : profileTest m = false)
    {xs : List Word} (hc : ValidCode xs) : endMatrix xs ≠ m := by
  intro e
  have hi := feasible_complete (fun t => m t.1 t.2)
    (todo := allCells) (common := List.finRange 729) (f := 9) (by decide)
    (by decide) hc (by simp) (by intro t _; rw [group_length,e]; exact Nat.le_refl _)
  change profileTest m = true at hi
  simp [checked] at hi

end EditCode.MatrixSearch
