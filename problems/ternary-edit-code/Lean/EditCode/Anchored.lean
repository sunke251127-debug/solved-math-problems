import EditCode.Search

namespace EditCode.Anchored

/-- Choose k compatible anchors, then call a decision procedure on their
    common neighbors. Skipping a candidate only removes it from the anchor pool:
    it may still be selected by the residual procedure. -/
def search {α : Type} (edge : α → α → Bool) (residual : List α → Bool) :
    Nat → Nat → List α → List α → Bool
  | _, 0, _, common => residual common
  | 0, _+1, _, _ => false
  | _+1, _+1, [], _ => false
  | fuel+1, k+1, x::xs, common =>
    if xs.length < k then false else
      search edge residual fuel k (xs.filter (edge x)) (common.filter (edge x)) ||
      search edge residual fuel (k+1) xs common

theorem complete {α : Type} (edge : α → α → Bool) (residual : List α → Bool)
    (sym : ∀ {x y}, edge x y = true → edge y x = true)
    (irr : ∀ x, edge x x = false)
    {A B pool common : List α} {fuel k : Nat}
    (hf : pool.length ≤ fuel) (ha : A.Pairwise (fun x y => edge x y = true))
    (hpool : ∀ x ∈ A, x ∈ pool) (hk : k ≤ A.length)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, edge x y = true)
    (hcommon : ∀ y ∈ B, y ∈ common)
    (finish : ∀ us : List α, (∀ y ∈ B, y ∈ us) → residual us = true) :
    search edge residual fuel k pool common = true := by
  classical
  have hirr : ∀ x, ¬ edge x x = true := fun x => by simp [irr]
  induction fuel generalizing k pool common A with
  | zero =>
    cases k with
    | zero => exact finish common hcommon
    | succ k => have := Search.length_le_pool (R := fun a b => edge a b = true) sym hirr ha hpool; omega
  | succ n ih =>
    cases k with
    | zero => exact finish common hcommon
    | succ k =>
      cases pool with
      | nil =>
        have hh := Search.length_le_pool (R := fun a b => edge a b = true) sym hirr ha hpool
        change A.length ≤ 0 at hh
        omega
      | cons x xs =>
        have hh := Search.length_le_pool (R := fun a b => edge a b = true) sym hirr ha hpool
        simp only [List.length_cons] at hf hh
        have ht : xs.length ≤ n := by omega
        have hs : ¬ xs.length < k := by omega
        by_cases hx : x ∈ A
        · obtain ⟨r,hl,hr,hm⟩ := Search.remove_vertex (R := fun a b => edge a b = true) sym ha hx
          have ha' : ∀ y ∈ r, y ∈ xs.filter (edge x) := by
            intro y hy
            exact List.mem_filter.mpr
              ⟨Search.tail_contains (R := fun a b => edge a b = true) hirr (hpool y (hm y hy).1) (hm y hy).2, (hm y hy).2⟩
          have hcommon' : ∀ y ∈ B, y ∈ common.filter (edge x) := by
            intro y hy
            exact List.mem_filter.mpr ⟨hcommon y hy,hcross x hx y hy⟩
          have yes := ih (Nat.le_trans (List.length_filter_le ..) ht) hr ha'
            (show k ≤ r.length by omega) (fun y hy => hcross y (hm y hy).1) hcommon'
          simp [search,hs,yes]
        · have hpool' : ∀ y ∈ A, y ∈ xs := by
            intro y hy
            exact (List.mem_cons.mp (hpool y hy)).resolve_left (fun e => hx (e ▸ hy))
          have yes := ih ht ha hpool' hk hcross hcommon
          simp [search,hs,yes]

/-- Take exactly k chosen entries satisfying p out of any clique, preserving
    compatibility of both parts irrespective of their original order. -/
theorem split_hits {α : Type} {R : α → α → Prop}
    (sym : ∀ {x y}, R x y → R y x) (p : α → Bool) {c : List α}
    (hc : c.Pairwise R) (k : Nat) (hk : k ≤ (c.filter p).length) :
    ∃ A B : List α, A.length = k ∧ A.length + B.length = c.length ∧
      A.Pairwise R ∧ B.Pairwise R ∧ (∀ x ∈ A, ∀ y ∈ B, R x y) ∧
      (∀ x ∈ A, x ∈ c ∧ p x = true) ∧ (∀ y ∈ B, y ∈ c) := by
  induction c generalizing k with
  | nil =>
    simp at hk
    subst k
    exact ⟨[],[],by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hc
    cases k with
    | zero => exact ⟨[],x::xs,rfl,by simp,.nil,hc,by simp,by simp,fun _ h => h⟩
    | succ k =>
      by_cases hp : p x = true
      · simp [hp] at hk
        obtain ⟨A,B,hl,hs,ha,hb,hab,hA,hB⟩ := ih hxs k (by omega)
        refine ⟨x::A,B,by simp [hl],by simp only [List.length_cons]; omega,
          List.pairwise_cons.mpr ⟨fun y hy => hx y (hA y hy).1,ha⟩,hb,?_,?_,?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl|ht
          · exact fun z hz => hx z (hB z hz)
          · exact hab y ht
        · intro y hy
          rcases List.mem_cons.mp hy with rfl|ht
          · exact ⟨List.mem_cons_self,hp⟩
          · exact ⟨List.mem_cons_of_mem x (hA y ht).1,(hA y ht).2⟩
        · exact fun y hy => List.mem_cons_of_mem x (hB y hy)
      · have hp' : p x = false := Bool.eq_false_iff.mpr hp
        simp [hp'] at hk
        obtain ⟨A,B,hl,hs,ha,hb,hab,hA,hB⟩ := ih hxs (k+1) hk
        refine ⟨A,x::B,hl,by simp only [List.length_cons]; omega,ha,
          List.pairwise_cons.mpr ⟨fun y hy => hx y (hB y hy),hb⟩,?_,?_,?_⟩
        · intro y hy z hz
          rcases List.mem_cons.mp hz with rfl|ht
          · exact sym (hx y (hA y hy).1)
          · exact hab y hy z ht
        · exact fun y hy => ⟨List.mem_cons_of_mem x (hA y hy).1,(hA y hy).2⟩
        · intro y hy
          exact (List.mem_cons.mp hy).elim (fun h => h ▸ List.mem_cons_self)
            (fun ht => List.mem_cons_of_mem x (hB y ht))

end EditCode.Anchored
