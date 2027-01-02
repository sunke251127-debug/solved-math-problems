import SplitProject

/-! The first relevant point, retaining the possibility of a switch at
a point outside W. All events here are rational indicator functions. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}

def pool (R W : Finset α) : ℚ :=
  (W.card:ℚ) + (R \ W).card - R.card/2

theorem pool_size (R W : Finset α) : pool R W = size R (R ∪ W) := by
  have e : (R ∪ W) \ W = R \ W := by ext; simp; tauto
  have c := card_sdiff_add_card_eq_card (show W ⊆ R ∪ W from subset_union_right)
  rw [e] at c
  rw [size_formula subset_union_left]
  unfold pool
  have d : ((R \ W).card:ℚ) + W.card = (R ∪ W).card := by exact_mod_cast c
  linarith

theorem pool_pos (R : Finset α) (w : W.Nonempty) : 0 < pool R W := by
  rw [pool_size]
  exact size_pos R (w.mono subset_union_right)

theorem split_first {f : Reading α} (fw : Local W f) (w : W.Nonempty)
    (rs : R ⊆ S) (ws : W ⊆ S) :
    pool R W * avg R S f =
    (∑ x ∈ W, rate R x * avg (step R x) (S.erase x) (fun o => f (front x o))) +
      ((R \ W).card:ℚ)/2 * avg ∅ S f := by
  have u := union_subset rs ws
  have q : (R ∪ W).Nonempty := w.mono subset_union_right
  have a : Local (R ∪ W) f := fun o p h => fw o p
    (fun x m y n => h x (mem_union_right _ m) y (mem_union_right _ n))
  rw [pool_size,project subset_union_left u a,average _ _ q,
    ← sum_sdiff (show W ⊆ R ∪ W from subset_union_right),add_comm]
  congr 1
  · refine sum_congr rfl fun x m => ?_
    have b := after a x
    rw [← project (retain_step (show R ⊆ R ∪ W from subset_union_left) x)
      (erase_subset_erase x u) b]
  · have e : (R ∪ W) \ W = R \ W := by ext; simp; tauto
    rw [e]
    calc
      _ = ∑ _x ∈ R \ W, (1:ℚ)/2 * avg ∅ S f := by
        refine sum_congr rfl fun x m => ?_
        obtain ⟨p,n⟩ := mem_sdiff.mp m
        have h : W ⊆ (R ∪ W).erase x :=
          fun y ym => mem_erase.mpr ⟨fun e' => n (e' ▸ ym),mem_union_right _ ym⟩
        rw [rate,if_pos p,step,if_pos p,skipped fw n,project (empty_subset _) h fw,
          project (empty_subset _) ws fw]
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

noncomputable def hit (p : Prop) : ℚ := by classical exact if p then 1 else 0

theorem hit_yes {p : Prop} (h : p) : hit p = 1 := by unfold hit; rw [if_pos h]
theorem hit_no {p : Prop} (h : ¬p) : hit p = 0 := by unfold hit; rw [if_neg h]
theorem hit_nonneg (p : Prop) : 0 ≤ hit p := by unfold hit; split <;> norm_num
theorem hit_le (p : Prop) : hit p ≤ 1 := by unfold hit; split <;> norm_num

def early (x : α) (B : Finset α) (o : α → ℕ) := ∀ y ∈ B, o x < o y
noncomputable def first (x : α) (B : Finset α) : Reading α := fun o => hit (early x B o)
noncomputable def both (x y : α) (B : Finset α) : Reading α :=
  fun o => hit (early x B o ∧ early y B o)

theorem early_here (h : x ∉ B) (o : α → ℕ) : early x B (front x o) := by
  intro y ym
  simp [front,show y≠x from fun e => h (e ▸ ym)]

theorem early_lost (h : x ∈ B) (y : α) (o : α → ℕ) : ¬early y B (front x o) := by
  intro q
  simpa [front] using q x h

theorem early_skip (h : x ∉ B) (n : y ≠ x) (o : α → ℕ) :
    early y B (front x o) ↔ early y B o := by
  have a (z : α) (m : z ∈ B) : front x o y < front x o z ↔ o y < o z := by
    simp [front,n,show z≠x from fun e => h (e ▸ m)]
  exact ⟨fun t z m => (a z m).mp (t z m), fun t z m => (a z m).mpr (t z m)⟩

omit [LinearOrder α] in
theorem early_same {o p : α → ℕ} (eq : Same W o p) (a : x ∈ W)
    (b : B ⊆ W) : early x B o ↔ early x B p :=
  ⟨fun h _ m => (eq _ a _ (b m)).mp (h _ m), fun h _ m => (eq _ a _ (b m)).mpr (h _ m)⟩

theorem local_first (x : α) (B : Finset α) : Local (insert x B) (first x B) := by
  intro o p eq
  unfold first
  rw [early_same eq (mem_insert_self _ _) (subset_insert _ _)]

theorem local_both (x y : α) (B : Finset α) : Local (insert x (insert y B)) (both x y B) := by
  intro o p eq
  have a : B ⊆ insert x (insert y B) := Subset.trans (subset_insert _ _) (subset_insert _ _)
  unfold both
  rw [early_same eq (mem_insert_self _ _) a,
      early_same eq (mem_insert_of_mem (mem_insert_self y B)) a]

end Screening.Split.Ordering
