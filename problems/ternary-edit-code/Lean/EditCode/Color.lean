import EditCode.Search

namespace EditCode.Search

/-- Validate an arbitrary vertex coloring: equally colored vertices have no edge. -/
def checkColor {α : Type} (edge : α → α → Bool) (bound : Nat)
    (pool : List α) (color : α → Nat) : Bool :=
  let tagged := pool.map fun x => (x, color x)
  tagged.all (fun a => a.2 < bound) &&
    tagged.all (fun a => tagged.all (fun b => a.2 != b.2 || !edge a.1 b.1))

theorem checkColor_bound {α : Type} (edge : α → α → Bool) {bound : Nat}
    {pool c : List α} {color : α → Nat} (ok : checkColor edge bound pool color = true)
    (hc : c.Pairwise (fun a b => edge a b = true)) (hin : ∀ x ∈ c, x ∈ pool) :
    c.length ≤ bound := by
  let tagged := pool.map fun x => (x, color x)
  have htag (x : α) (hx : x ∈ c) : (x, color x) ∈ tagged :=
    List.mem_map.mpr ⟨x, hin x hx, rfl⟩
  simp only [checkColor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have hcolors : (c.map color).Pairwise (· ≠ ·) := by
    apply List.pairwise_map.mpr
    apply hc.imp_of_mem
    intro x y hx hy hxy heq
    have h := ok.2 _ (htag x hx) _ (htag y hy)
    simp [heq, hxy] at h
  have hbound := length_le_pool (R := fun a b : Nat => a ≠ b) (@Ne.symm Nat)
    (fun x h => h rfl) (pool := List.range bound) hcolors (by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      exact List.mem_range.mpr (ok.1 _ (htag x hx)))
  simpa using hbound

def placeColor {α : Type} (edge : α → α → Bool) (v : α) :
    List (List α) → List (List α)
  | [] => [[v]]
  | bin :: bins =>
    if bin.all (fun x => !edge v x) then (v :: bin) :: bins
    else bin :: placeColor edge v bins

def greedyCut {α : Type} [BEq α] (edge : α → α → Bool) (bound : Nat)
    (pool : List α) : Bool :=
  let bins := pool.foldl (fun cs v => placeColor edge v cs) []
  decide (bins.length ≤ bound) &&
    checkColor edge bound pool (fun v => bins.findIdx (fun bin => bin.contains v))

theorem greedyCut_bound {α : Type} [BEq α] (edge : α → α → Bool) {bound : Nat}
    {pool c : List α} (ok : greedyCut edge bound pool = true)
    (hc : c.Pairwise (fun a b => edge a b = true)) (hin : ∀ x ∈ c, x ∈ pool) :
    c.length ≤ bound := by
  simp only [greedyCut, Bool.and_eq_true] at ok
  exact checkColor_bound edge ok.2 hc hin

def coloredClique {α : Type} [BEq α] (edge : α → α → Bool) :
    Nat → Nat → List α → Bool
  | _, 0, _ => true
  | 0, _+1, _ => false
  | _+1, _+1, [] => false
  | fuel+1, k+1, x :: xs =>
    if xs.length < k || greedyCut edge k (x :: xs) then false else
      coloredClique edge fuel k (xs.filter (edge x)) ||
        coloredClique edge fuel (k+1) xs

theorem coloredClique_complete {α : Type} [BEq α] (edge : α → α → Bool)
    (sym : ∀ {a b}, edge a b = true → edge b a = true)
    (irr : ∀ x, edge x x = false) {fuel k : Nat} {pool c : List α}
    (hf : pool.length ≤ fuel) (hc : c.Pairwise (fun a b => edge a b = true))
    (hin : ∀ x ∈ c, x ∈ pool) (hk : k ≤ c.length) :
    coloredClique edge fuel k pool = true := by
  classical
  let R := fun a b => edge a b = true
  have hirr : ∀ x, ¬ R x x := fun x => by simp [R, irr]
  have hcapacity := length_le_pool (R := R) sym hirr hc hin
  induction fuel generalizing k pool c with
  | zero => cases k with
    | zero => rfl
    | succ k => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases pool with
      | nil => simp only [List.length_nil] at hcapacity; omega
      | cons x xs =>
        simp only [List.length_cons] at hf hcapacity
        have ht : xs.length ≤ n := by omega
        have hshort : ¬ xs.length < k := by omega
        have hcut : greedyCut edge k (x :: xs) = false := by
          cases hh : greedyCut edge k (x :: xs) with
          | false => rfl
          | true => have := greedyCut_bound edge hh hc hin; omega
        by_cases hx : x ∈ c
        · obtain ⟨r, hlen, hr, hmem⟩ := remove_vertex (R := R) sym hc hx
          have hsub : ∀ y ∈ r, y ∈ xs.filter (edge x) := by
            intro y hy
            have p := hmem y hy
            exact List.mem_filter.mpr ⟨tail_contains (R := R) hirr (hin y p.1) p.2, p.2⟩
          have hf' := Nat.le_trans (List.length_filter_le (edge x) xs) ht
          have yes := ih hf' hr hsub (show k ≤ r.length by omega)
            (length_le_pool (R := R) sym hirr hr hsub)
          simp [coloredClique, hshort, hcut, yes]
        · have hsub : ∀ y ∈ c, y ∈ xs := fun y hy =>
            (List.mem_cons.mp (hin y hy)).resolve_left (fun h => hx (h ▸ hy))
          have yes := ih ht hc hsub hk (length_le_pool (R := R) sym hirr hc hsub)
          simp [coloredClique, hshort, hcut, yes]

end EditCode.Search
