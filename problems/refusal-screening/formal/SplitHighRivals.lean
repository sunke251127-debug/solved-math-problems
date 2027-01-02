import SplitHighLive

/-! Distinct positive claims have the same last endpoint. Exactly two
can coexist and their shares are complementary. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


variable {k r : Option α}

theorem earlier (w : Tests E C) (p : Live E C o a v k) (q : Live E C o b u r)
    (low : o u ≤ o v) : u=v ∧ (b=a ∨ b ∈ C {a,v}) := by
  have bu := q.time
  have av := p.time
  by_cases eq : ({b,u} : Finset α)={a,v}
  · have y : v ∈ ({b,u} : Finset α) := by rw [eq];simp
    have x : b ∈ ({a,v} : Finset α) := by rw [← eq];simp
    simp only [mem_insert,mem_singleton] at y x
    rcases y with rfl|rfl
    · omega
    exact ⟨rfl,Or.inl (x.resolve_right (fun e => bu.ne (congrArg o e)))⟩
  obtain ⟨j,m,g⟩ := w.meet _ p.edge _ (mem_erase.mpr ⟨eq,q.edge⟩)
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact ⟨p.delay _ g (bu.le.trans low) _ (adjacent.mpr q.edge) low,Or.inr g⟩
  · have a1 := p.delay _ g low _ (pair_left q.edge) (bu.le.trans low)
    subst b
    omega

theorem centre (w : Tests E C) (p : Live E C o a v k) (q : Live E C o b u r) :
    u=v := by
  rcases le_total (o u) (o v) with h|h
  · exact (earlier w p q h).1
  · exact (earlier w q p h).1.symm

theorem rival (w : Tests E C) (p : Live E C o a v k) (q : Live E C o b v r)
    (n : b ≠ a) : k=some b := by
  refine (p.code b).mpr ⟨(earlier w p q le_rfl).2.resolve_left n,q.time.le,?_⟩
  intro h
  obtain ⟨l,m⟩ := omit_leaf h n
  have u := (mem_filter.mp m).2
  have t : a ∈ omitSet E b v := by
    rw [omitSet,if_pos u]
    exact mem_filter.mpr ⟨pair_left p.edge,l⟩
  exact (p.leads _ h n).not_ge (q.leads _ t n.symm).le

theorem tag_unique (p : Live E C o a v k) (q : Live E C o a v r) : k=r := by
  have e (j : α) : k=some j ↔ r=some j := (p.code j).trans (q.code j).symm
  cases k with
  | none =>
    cases r with
    | none => rfl
    | some j => exact (e j).mpr rfl
  | some j => exact ((e j).mp rfl).symm

theorem claim_unit (E : Fam α) (C : Finset α → Finset α) (i : Tag α) (o : α → ℕ) :
    token E C i o ≤ 1 := by
  obtain ⟨⟨a,v⟩,_|j⟩ := i
  · exact hit_le _
  · rw [token]
    exact (mul_le_mul_of_nonneg_right (share_le _ _ _ _) (hit_nonneg _)).trans
      (by rw [one_mul];exact hit_le _)

theorem bound_tied (_p : {a,v} ∈ E) (q : {b,v} ∈ E) (C : Finset α → Finset α)
    (o : α → ℕ) :
    token E C ((a,v),some b) o ≤ (deg E b:ℚ) / (deg E a + (deg E b:ℚ)) := by
  rw [token]
  have h : share E a v b ≤ (deg E b:ℚ) / (deg E a + (deg E b:ℚ)) := by
    rw [share,if_pos (pair_left q)]
    split
    · positivity
    split
    · positivity
    exact le_rfl
  exact (mul_le_mul_of_nonneg_right h (hit_nonneg _)).trans (mul_le_of_le_one_right
    (by positivity) (hit_le _))

theorem twin_bound (p : {a,v} ∈ E) (q : {b,v} ∈ E) (C : Finset α → Finset α)
    (o : α → ℕ) :
    token E C ((a,v),some b) o + token E C ((b,v),some a) o ≤ 1 := by
  refine (add_le_add (bound_tied p q C o) (bound_tied q p C o)).trans ?_
  have z : (0:ℚ) < deg E a := by exact_mod_cast pos_left p
  rw [add_comm (deg E b:ℚ),← add_div, add_comm (deg E b:ℚ),div_self (by positivity)]

theorem others (w : Tests E C) (c : PairCover E T)
    (p : Live E C o a v k) {i : Tag α} (h : i ∈ (deck E C).erase ((a,v),k))
    (nz : token E C i o ≠ 0) : ∃ b, k=some b ∧ i=((b,v),some a) ∧ {b,v} ∈ E := by
  obtain ⟨⟨b,u⟩,r⟩ := i
  obtain ⟨ne,m⟩ := mem_erase.mp h
  have q := live c w m nz
  obtain rfl := centre w p q
  have n : b ≠ a := by
    rintro rfl
    exact ne (by rw [tag_unique p q])
  exact ⟨b,rival w p q n,by rw [rival w q p n.symm],q.edge⟩

theorem atom_limit (c : PairCover E T) (w : Tests E C) (o : α → ℕ) :
    (∑ i ∈ deck E C, token E C i o) ≤ 1 := by
  by_cases u : ∃ i ∈ deck E C, token E C i o ≠ 0
  · obtain ⟨⟨⟨a,v⟩,k⟩,m,n⟩ := u
    have p := live c w m n
    rw [← add_sum_erase _ _ m]
    by_cases h : ∃ i ∈ (deck E C).erase ((a,v),k), token E C i o ≠ 0
    · obtain ⟨i,f,ne⟩ := h
      obtain ⟨b,g,rfl,q⟩ := others w c p f ne
      rw [sum_eq_single_of_mem _ f]
      · rw [g]
        exact twin_bound p.edge q _ _
      intro x xm diff
      by_contra nn
      obtain ⟨j,jk,rfl,_⟩ := others w c p xm nn
      exact diff (by rw [Option.some.inj (jk.symm.trans g)])
    · push Not at h
      rw [sum_eq_zero h,add_zero]
      exact claim_unit _ _ _ _
  · push Not at u
    rw [sum_eq_zero u]
    norm_num

end Screening.Split.High
