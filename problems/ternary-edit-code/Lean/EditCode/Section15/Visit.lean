import EditCode.Color
import EditCode.Anchored

namespace EditCode.FixedSection.Section15

/-- Verify every completed choice in a pool. The callback receives all chosen
    vertices and their common neighborhood. -/
def visit {α : Type} [BEq α] (edge : α → α → Bool) (useColor : Bool)
    (finish : List α → List α → Bool) : Nat → Nat → List α → List α → List α → Bool
  | _, 0, _, common, selected => finish selected common
  | 0, _+1, _, _, _ => true
  | _+1, _+1, [], _, _ => true
  | fuel+1, k+1, x::xs, common, selected =>
    if xs.length < k || (useColor && Search.greedyCut edge k (x::xs)) then true else
    visit edge useColor finish fuel k (xs.filter (edge x)) (common.filter (edge x)) (x::selected) &&
    visit edge useColor finish fuel (k+1) xs common selected

theorem visit_complete {α : Type} [BEq α] (edge : α → α → Bool) (useColor : Bool)
    (finish : List α → List α → Bool) (sym : ∀ {x y}, edge x y = true → edge y x = true)
    (irr : ∀ x, edge x x = false) {A B pool common selected : List α} {fuel k : Nat}
    (hf : pool.length ≤ fuel) (ha : A.Pairwise (fun x y => edge x y = true))
    (hp : ∀ x ∈ A, x ∈ pool) (hk : k ≤ A.length)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, edge x y = true) (hb : ∀ y ∈ B, y ∈ common)
    (ok : visit edge useColor finish fuel k pool common selected = true) :
    ∃ chosen rem : List α, (∀ x ∈ chosen, x ∈ A ∨ x ∈ selected) ∧
      (∀ y ∈ B, y ∈ rem) ∧ finish chosen rem = true := by
  have irr' : ∀ x, ¬ edge x x = true := fun x => by simp [irr]
  induction fuel generalizing k pool common selected A with
  | zero =>
    cases k with
    | zero => exact ⟨selected,common,fun _ h => Or.inr h,hb,ok⟩
    | succ k => have := Search.length_le_pool (R := fun x y => edge x y = true) sym irr' ha hp; omega
  | succ fuel ih =>
    cases k with
    | zero => exact ⟨selected,common,fun _ h => Or.inr h,hb,ok⟩
    | succ k =>
      have bound := Search.length_le_pool (R := fun x y => edge x y = true) sym irr' ha hp
      cases pool with
      | nil => simp only [List.length_nil] at bound; omega
      | cons x xs =>
        simp only [List.length_cons] at hf bound
        have ht : xs.length ≤ fuel := by omega
        have hs : ¬ xs.length < k := by omega
        have hcut : Search.greedyCut edge k (x :: xs) = false := by
          cases h : Search.greedyCut edge k (x::xs) with
          | false => rfl
          | true => have := Search.greedyCut_bound edge h ha hp; omega
        simp only [visit,hs,decide_false,Bool.false_or,hcut,Bool.and_false,
          Bool.false_eq_true,if_false,Bool.and_eq_true] at ok
        by_cases hx : x ∈ A
        · obtain ⟨r,hl,hr,hm⟩ := Search.remove_vertex (R := fun x y => edge x y = true) sym ha hx
          have hp' : ∀ y ∈ r, y ∈ xs.filter (edge x) := by
            intro y hy
            have p := hm y hy
            exact List.mem_filter.mpr ⟨Search.tail_contains (R := fun x y => edge x y = true) irr' (hp y p.1) p.2,p.2⟩
          have hb' : ∀ y ∈ B, y ∈ common.filter (edge x) := fun y hy =>
            List.mem_filter.mpr ⟨hb y hy,hcross x hx y hy⟩
          obtain ⟨chosen,rem,hc,hb2,fin⟩ :=
            ih (Nat.le_trans (List.length_filter_le ..) ht) hr hp' (by omega : k ≤ r.length)
              (fun y hy => hcross y (hm y hy).1) hb' ok.1
          refine ⟨chosen,rem,fun y hy => ?_,hb2,fin⟩
          rcases hc y hy with hr' | hs'
          · exact Or.inl (hm y hr').1
          · rcases List.mem_cons.mp hs' with rfl | hs'
            · exact Or.inl hx
            · exact Or.inr hs'
        · have hp' : ∀ y ∈ A, y ∈ xs := fun y hy =>
            (List.mem_cons.mp (hp y hy)).resolve_left (fun eq => hx (eq ▸ hy))
          exact ih ht ha hp' hk hcross hb ok.2

end EditCode.FixedSection.Section15
