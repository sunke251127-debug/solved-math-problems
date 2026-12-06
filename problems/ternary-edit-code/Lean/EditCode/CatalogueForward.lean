import EditCode.CatalogueSearch

namespace EditCode.CatalogueForward
open CatalogueSearch (Slot Problem Domains restrict visit rank)

private def fill (p : Problem) (dom : Domains) (ws : List Word) : List Slot → Domains → Option Domains
  | [], acc => some acc
  | s::ss, acc =>
    let n := restrict p dom s ws
    if n = 0 then none else fill p dom ws ss (acc.set s.val n)

private theorem fill_spec (p : Problem) (dom : Domains) (ws : List Word) (todo : List Slot)
    (nonempty : ∀ s ∈ todo, restrict p dom s ws ≠ 0) (acc : Domains) :
    ∃ out, fill p dom ws todo acc = some out ∧ ∀ s : Slot,
      out[s.val] = if s ∈ todo then restrict p dom s ws else acc[s.val] := by
  induction todo generalizing acc with
  | nil => exact ⟨acc,rfl,by simp⟩
  | cons s ss ih =>
    obtain ⟨out,eq,spec⟩ := ih (fun t ht => nonempty t (List.mem_cons_of_mem _ ht))
      (acc.set s.val (restrict p dom s ws))
    refine ⟨out,by simpa [fill,nonempty s List.mem_cons_self] using eq,?_⟩
    intro t
    rw [spec t]
    by_cases tail : t ∈ ss
    · simp [tail]
    · by_cases same : t = s
      · subst t; simp [tail]
      · have nval : s.val ≠ t.val := fun e => same (Fin.ext e.symm)
        simp [tail,same,Vector.getElem_set_ne s.isLt t.isLt nval]

def solve (p : Problem) : Nat → List Slot → Domains → Bool
  | 0, _, _ => true
  | f+1, todo, dom =>
    if todo.any (fun s => dom[s.val] == 0) then false else
    match rank dom todo with
    | [] => true
    | s::rest => visit (fun j => if f = 0 then true else
        match fill p dom (p.words s j) rest (Vector.replicate 9 0) with
        | none => false
        | some out => solve p f rest out) dom[s.val]

private theorem fill_dead (p : Problem) (dom : Domains) (ws : List Word) (todo : List Slot)
    (s : Slot) (hs : s ∈ todo) (bad : restrict p dom s ws = 0) (acc : Domains) :
    fill p dom ws todo acc = none := by
  induction todo generalizing acc with
  | nil => simp at hs
  | cons t ts ih =>
    by_cases zero : restrict p dom t ws = 0
    · simp [fill,zero]
    · have st : s ≠ t := fun e => zero (e ▸ bad)
      simpa [fill,zero] using ih ((List.mem_cons.mp hs).resolve_left st) (acc.set t.val (restrict p dom t ws))

private theorem fill_live (p : Problem) (dom : Domains) (ws : List Word) (todo : List Slot)
    (ok : ∀ s ∈ todo, restrict p dom s ws ≠ 0) :
    fill p dom ws todo (Vector.replicate 9 0) = some (CatalogueSearch.tighten p dom todo ws) := by
  obtain ⟨out,eq,spec⟩ := fill_spec _ _ _ _ ok (Vector.replicate 9 0)
  rw [eq]
  congr 1
  apply Vector.ext
  intro i hi
  let s : Slot := ⟨i,hi⟩
  have h := spec s
  simp only [CatalogueSearch.tighten,Vector.getElem_ofFn]
  change out[s.val] = if todo.contains s then restrict p dom s ws else 0
  by_cases inside : s ∈ todo
  · have flag : todo.contains s = true := by simpa using inside
    simpa only [flag,inside,if_true] using h
  · have flag : todo.contains s = false := by simpa using inside
    simpa only [flag,inside,if_false,Vector.getElem_replicate] using h

theorem eq_original (p : Problem) (f : Nat) (todo : List Slot) (dom : Domains) :
    CatalogueSearch.solve p f todo dom = solve p f todo dom := by
  classical
  induction f generalizing todo dom with
  | zero => rfl
  | succ f ih =>
    rw [CatalogueSearch.solve,solve]
    split
    · rfl
    · cases r : rank dom todo with
      | nil => rfl
      | cons s rest =>
        simp only
        congr 1
        funext j
        cases f with
        | zero => rfl
        | succ f =>
          simp only [Nat.succ_ne_zero,if_false]
          by_cases ok : ∀ t ∈ rest, restrict p dom t (p.words s j) ≠ 0
          · rw [fill_live _ _ _ _ ok]
            exact ih _ _
          · have fail : ∃ t ∈ rest, restrict p dom t (p.words s j) = 0 := by
              apply Classical.byContradiction
              intro missing
              exact ok fun t ht z => missing ⟨t,ht,z⟩
            obtain ⟨t,ht,hz⟩ := fail
            rw [fill_dead _ _ _ _ t ht hz]
            have flag : rest.contains t = true := by simpa using ht
            have zero : (CatalogueSearch.tighten p dom rest (p.words s j))[t.val] = 0 := by
              simpa only [CatalogueSearch.tighten,Vector.getElem_ofFn,flag,if_true] using hz
            have any : rest.any (fun u : Slot =>
              (CatalogueSearch.tighten p dom rest (p.words s j))[u.val] == 0) = true :=
              List.any_eq_true.mpr ⟨t,ht,by simp [zero]⟩
            rw [CatalogueSearch.solve,if_pos any]

end EditCode.CatalogueForward
