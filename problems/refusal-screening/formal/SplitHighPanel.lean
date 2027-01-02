import SplitHighRates

/-! The geometry of one edge and its disjoint test. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


/-- The natural numbers in the local calculation are witness sizes,
not necessarily minimum witness sizes. B bounds every degree. -/
structure Panel (E : Fam α) (T : Finset α) (C : Finset α → Finset α)
    (B : ℕ) : Prop where
  cover : PairCover E T
  tests : Tests E C
  min_size : ∀ e ∈ E, 3 ≤ (patch C e).card
  max_size : ∀ e ∈ E, (patch C e).card ≤ B+1

variable {B : ℕ}

theorem Panel.lim (p : Panel E T C B) (x : α) : deg E x ≤ B := by
  rcases (nbr E x).eq_empty_or_nonempty with u|⟨y,m⟩
  · simp [deg,u]
  have e := adjacent.mp m
  have b := p.max_size _ e
  rw [patch_size p.cover p.tests e] at b
  exact (degree_le p.cover p.tests e (by simp)).trans (by omega)

theorem Panel.high (p : Panel E T C B) (m : e ∈ E) : 2 < ((patch C e).card:ℚ) := by
  exact_mod_cast p.min_size _ m

theorem far_cap (p : Panel E T C B) (m : {a,v} ∈ E) (n : j ∈ nbr E v) :
    far E C {a,v} j + deg E v ≤ B ∧ far E C {a,v} j + 1 ≤ deg E j := by
  let W := patch C {a,v}
  let F := nbr E j \ W
  let R := insert v (nbr E v)
  have u : v ∈ W := (patch_both C a v).2
  have vw : R ⊆ W := insert_subset u (nearby p.tests m (by simp))
  have s : F ∪ R ⊆ patch C {v,j} := by
    have vy := adjacent.mp n
    exact union_subset (Subset.trans sdiff_subset (nearby p.tests vy (by simp)))
      (insert_subset (patch_both C v j).1 (nearby p.tests vy (by simp)))
  have dis : Disjoint F R := disjoint_left.mpr (fun _ x y => (mem_sdiff.mp x).2 (vw y))
  have q := (card_le_card s).trans (p.max_size _ (adjacent.mp n))
  rw [card_union_of_disjoint dis,show R=insert v (nbr E v) by rfl,
    card_insert_of_notMem (no_loop p.cover v)] at q
  have a1 : F ⊆ (nbr E j).erase v := by
    intro x h
    obtain ⟨r,t⟩ := mem_sdiff.mp h
    exact mem_erase.mpr ⟨fun e => t (e.symm ▸ u),r⟩
  exact ⟨by change F.card + (nbr E v).card ≤ B;omega,
    (Nat.succ_le_succ (card_le_card a1)).trans (card_erase_add_one (flip.mp n)).le⟩

def arm (E : Fam α) (v a : α) := nbr E v \ insert a (nbr E a)
def vacant (E : Fam α) (C : Finset α → Finset α) (a v : α) :=
  C {a,v} \ (nbr E a ∪ nbr E v)
def common (E : Fam α) (a v : α) := nbr E a ∩ nbr E v

theorem stem (c : PairCover E T) (m : {a,v} ∈ E) :
    (arm E v a).card + (common E a v).card + 1 = deg E v := by
  have x : nbr E v \ nbr E a = insert a (arm E v a) := by
    have na := no_loop c a
    have ap := pair_left m
    ext y
    simp only [mem_sdiff,mem_insert,arm]
    by_cases q : y=a
    · simp [q,na,ap]
    · simp [q]
  have j := card_sdiff_add_card_inter (nbr E v) (nbr E a)
  rw [x,card_insert_of_notMem (by simp [arm]),inter_comm] at j
  unfold common deg
  omega

theorem arm_mem (w : Tests E C) (m : {a,v} ∈ E) (q : j ∈ arm E v a) :
    j ∈ C {a,v} := by
  obtain ⟨h,n⟩ := mem_sdiff.mp q
  have y := nearby w m (by simp : v ∈ ({a,v} : Finset α)) h
  apply (mem_union.mp y).resolve_left
  intro k
  rcases mem_insert.mp k with z|z
  · exact n (mem_insert.mpr (Or.inl z))
  · exact n (mem_insert_of_mem ((mem_singleton.mp z).symm ▸ adjacent.mpr m))

theorem vacant_count (w : Tests E C) (m : {a,v} ∈ E) :
    (vacant E C a v).card + deg E a + deg E v =
      (patch C {a,v}).card + (common E a v).card := by
  have s : nbr E a ∪ nbr E v ⊆ patch C {a,v} :=
    union_subset (nearby w m (by simp)) (nearby w m (by simp))
  have q : patch C {a,v} \ (nbr E a ∪ nbr E v) = vacant E C a v := by
    ext y
    simp only [vacant,patch,mem_sdiff,mem_union]
    constructor
    · rintro ⟨z,n⟩
      refine ⟨z.resolve_left ?_,n⟩
      intro k
      rcases mem_insert.mp k with rfl|h
      · exact n (Or.inr (pair_left m))
      · exact n (Or.inl ((mem_singleton.mp h).symm ▸ adjacent.mpr m))
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  have z := card_sdiff_add_card_eq_card s
  rw [q] at z
  have y := card_union_add_card_inter (nbr E a) (nbr E v)
  unfold deg common
  omega

theorem leaves_in_arm (c : PairCover E T) (m : {a,v} ∈ E)
    (q : j ∈ leaves E v) (n : j ≠ a) : j ∈ arm E v a := by
  refine mem_sdiff.mpr ⟨(mem_filter.mp q).1,fun h => ?_⟩
  exact distinct c m (leaf_unique q (flip.mp ((mem_insert.mp h).resolve_left n)))

end Screening.Split.High
