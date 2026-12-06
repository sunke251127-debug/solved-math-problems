import EditCode.Row12Data
import EditCode.Double13FilterBase

namespace EditCode.Row12
open Row12Groups (makeWord)
open CatalogueSearch (visit visit_complete weight)
abbrev Quota := Digit → K

def entries (q : Quota) (s : Digit) (i : Nat) :=
  (bank[(q s).val].entries[i]?).getD []

theorem entries_at (q : Quota) (s : Digit) (i : Nat) (h : i < (FourCatalogue.vertices (q s).val).size) :
    entries q s i = (FourCatalogue.vertices (q s).val)[i] := by
  simp [entries,bank,CatalogueData.buildCatalog,h]

private def restrict (q : Quota) (g s : Digit) (vs : List Mid) (acc : Nat) :=
  vs.foldl (fun n u => n &&& allowedFrom (makeWord g u) s (q s)) acc

private def updated (q : Quota) (dom : Domains) (g : Digit) (rest : List Digit)
    (vs : List Mid) : Domains :=
  Vector.ofFn fun s => if rest.contains s then restrict q g s vs dom[s.val] else 0

private def residual (g : Digit) (vs : List Mid) (low : Nat) :=
  vs.foldl (fun n u => n &&& PackedAdj.adj (makeWord g u)) low

def finish (low : Nat) := ColorPivots.choose PackedAdj.adj (fun _ => true) 11 low 0

private def rank (dom : Domains) (todo : List Digit) :=
  (todo.map (fun s => (weight dom[s.val],s)) |>.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

private theorem rank_perm (dom : Domains) (todo : List Digit) : (rank dom todo).Perm todo := by
  unfold rank
  exact (List.mergeSort_perm _ _ |>.map Prod.snd).trans (by simp [Function.comp_def])

private theorem fold_hit (f : Mid → Nat) (vs : List Mid) (n i : Nat) (bit : n.testBit i = true)
    (h : ∀ v ∈ vs, (f v).testBit i = true) :
    (vs.foldl (fun m v => m &&& f v) n).testBit i = true := by
  induction vs generalizing n with
  | nil => exact bit
  | cons v vs ih =>
    apply ih
    · simp [bit,h v List.mem_cons_self]
    · exact fun u hu => h u (List.mem_cons_of_mem _ hu)

def solve (q : Quota) : Nat → List Digit → Domains → Nat → Bool
  | 0, _, _, low => finish low
  | f+1, todo, dom, low =>
    if todo.any (fun s => dom[s.val] == 0) then false else
    match rank dom todo with
    | [] => finish low
    | g::rest => visit (fun i =>
        let vs := entries q g i
        let next := updated q dom g rest vs
        if rest.any (fun s => next[s.val] == 0) then false else
          solve q f rest next (residual g vs low)) dom[g.val]

structure Selection (q : Quota) where
  id : Digit → Nat
  bound : ∀ s, id s < (FourCatalogue.vertices (q s).val).size
  cross : ∀ g s, g ≠ s → ∀ u ∈ entries q g (id g), ∀ v ∈ entries q s (id s),
    Compatible (makeWord g u) (makeWord s v)

private theorem no_empty {q : Quota} (pick : Selection q) {todo : List Digit} {dom : Domains}
    (live : ∀ s ∈ todo, dom[s.val].testBit (pick.id s) = true) :
    todo.any (fun s => dom[s.val] == 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨s,hs,zero⟩ := List.any_eq_true.mp yes
  have bit := live s hs
  simp [beq_iff_eq.mp zero] at bit

private theorem finish_yes {b : List Word} {low : Nat} (hb : ValidCode b) (size : 11 ≤ b.length)
    (inside : BitSearch.Contains low b) : finish low = true := by
  apply ColorPivots.choose_complete PackedAdj.adj _ PackedAdj.Native.sound
    (A := b) (B := []) hb inside size
  · simp
  · simp [BitSearch.Contains]
  · simp

theorem solve_complete {q : Quota} (pick : Selection q) {b : List Word}
    (good : ValidCode b) (size : 11 ≤ b.length)
    (toward : ∀ s, ∀ u ∈ entries q s (pick.id s), ∀ w ∈ b, Compatible (makeWord s u) w)
    (fuel : Nat) {todo : List Digit} {dom : Domains} {low : Nat} (uniq : todo.Nodup)
    (live : ∀ s ∈ todo, dom[s.val].testBit (pick.id s) = true)
    (lo : BitSearch.Contains low b) : solve q fuel todo dom low = true := by
  induction fuel generalizing todo dom low with
  | zero => exact finish_yes good size lo
  | succ f ih =>
    rw [solve,if_neg (by simp [no_empty pick live])]
    have hp := rank_perm dom todo
    cases e : rank dom todo with
    | nil => exact finish_yes good size lo
    | cons g rest =>
      rw [e] at hp
      have nd := List.nodup_cons.mp (hp.nodup_iff.mpr uniq)
      have sub (s : Digit) (hs : s ∈ rest) := hp.mem_iff.mp (List.mem_cons_of_mem _ hs)
      have gmem := hp.mem_iff.mp List.mem_cons_self
      apply visit_complete _ (live g gmem)
      let vs := entries q g (pick.id g)
      let next := updated q dom g rest vs
      have alive (s : Digit) (hs : s ∈ rest) : next[s.val].testBit (pick.id s) = true := by
        have flag : rest.contains s = true := by simpa using hs
        simp only [next,updated,Vector.getElem_ofFn,flag,if_true,restrict]
        apply fold_hit _ _ _ _ (live s (sub s hs))
        intro u hu
        apply accept_hit g s u (q s) _ (pick.bound s)
        intro v hv
        apply pick.cross g s (fun e => nd.1 (e ▸ hs)) u hu v
        simpa only [entries_at q s _ (pick.bound s)] using hv
      change (if rest.any (fun s => next[s.val] == 0) then false else _) = true
      rw [if_neg (by simp [no_empty pick alive])]
      apply ih nd.2 alive
      intro w hw
      exact fold_hit _ _ _ _ (lo w hw) (fun v hv => PackedAdj.Native.sound (toward g v hv w hw))

abbrev Shape := K × K × K

def quota (p : Shape) (s : Digit) : K :=
  if s = 0 then p.1 else if s = 1 then p.2.1 else p.2.2

def plans : List Shape := (List.finRange 7).flatMap fun a =>
  (List.finRange 7).flatMap fun b => ((List.finRange 7).filter (fun c =>
    decide (a.val+b.val+c.val = 12))).map (fun c => (a,b,c))

theorem plan_of (q : Quota) (total : (q 0).val+(q 1).val+(q 2).val = 12) :
    ∃ p ∈ plans, quota p = q := by
  refine ⟨(q 0,q 1,q 2),?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨q 0,by simp,List.mem_flatMap.mpr ⟨q 1,by simp,
      List.mem_map.mpr ⟨q 2,by simp [total],rfl⟩⟩⟩
  · funext s
    have three : ∀ z : Digit, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    rcases three s with rfl|rfl|rfl <;> simp [quota]

def test (core : Nat) : Bool :=
  let allowed := Double13.meet (Double13.neighbors 0) 13 core BitSearch.whole
  let pre := views allowed
  let low := allowed &&& ResidualRows.rowMask 2
  plans.any fun p =>
    let q := quota p
    solve q 3 (List.finRange 3) (Vector.ofFn fun s => pre[s.val][(q s).val]) low

end EditCode.Row12
