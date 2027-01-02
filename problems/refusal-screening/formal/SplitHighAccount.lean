import SplitHighRivals

/-! Exact probabilities for the two orientations of one edge, with a
single probability budget for the whole graph. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


noncomputable def bank [Fintype α] (E : Fam α) (C : Finset α → Finset α) (i : Tag α) :=
  avg ∅ univ (token E C i)

noncomputable def credit [Fintype α] (E : Fam α) (C : Finset α → Finset α)
    (e : Finset α) := ∑ i ∈ cards C e, bank E C i

noncomputable def pocket [Fintype α] (E : Fam α) (C : Finset α → Finset α)
    (a v : α) := ∑ k ∈ reserve C {a,v}, bank E C ((a,v),k)

variable [Fintype α]

theorem budget (c : PairCover E T) (w : Tests E C) :
    (∑ e ∈ E, credit E C e) ≤ 1 := by
  have u := mono ∅ univ (f:=fun o => ∑ i ∈ deck E C, token E C i o) (g:=fun _ => 1)
    (atom_limit c w)
  rw [constant,integrate ∅ univ (deck E C) (token E C),deck,
    sum_biUnion (separated c C)] at u
  exact u

theorem credit_pair (E : Fam α) (C : Finset α → Finset α) (n : a ≠ v) :
    credit E C {a,v} = pocket E C a v + pocket E C v a := by
  unfold credit cards pocket
  rw [sum_product,ways_pair n, sum_pair (by simp [n]),pair_comm v a]

def headPay (h l : ℚ) := 1 / (h*(h-l))
def bonus (h a q : ℚ) := q*(2 / cube (h+a))

def far (E : Fam α) (C : Finset α → Finset α) (e : Finset α) (j : α) :=
  (nbr E j \ patch C e).card

def side (E : Fam α) (C : Finset α → Finset α) (a v j : α) :=
  bonus (patch C {a,v}).card (far E C {a,v} j) (share E a v j)

omit [Fintype α] in
theorem patch_both (C : Finset α → Finset α) (a v : α) :
    a ∈ patch C {a,v} ∧ v ∈ patch C {a,v} := by simp [patch]

theorem head_bank (c : PairCover E T) (w : Tests E C) (p : {a,v} ∈ E) :
    bank E C ((a,v),none) = headPay (patch C {a,v}).card (omitSet E a v).card := by
  obtain ⟨aa,va⟩ := patch_both C a v
  have vg : v ∈ cutDown E C a v :=
    mem_sdiff.mpr ⟨va,fun m => no_loop c v (omit_sub p m)⟩
  have sub : cutDown E C a v ⊆ (patch C {a,v}).erase a := by
    intro y ym
    obtain ⟨q,n⟩ := mem_sdiff.mp ym
    exact mem_erase.mpr ⟨fun e => n (e.symm ▸ in_omit p),q⟩
  have s : omitSet E a v ⊆ patch C {a,v} :=
    (omit_sub p).trans (nearby w p (by simp))
  have num : ((cutDown E C a v).card:ℚ)+(omitSet E a v).card=(patch C {a,v}).card := by
    exact_mod_cast card_sdiff_add_card_eq_card s
  rw [bank,token,two_formula (subset_univ _) aa sub vg,headPay,
    show ((cutDown E C a v).card:ℚ)=(patch C {a,v}).card-(omitSet E a v).card by
      linarith]

theorem side_bank (c : PairCover E T) (w : Tests E C)
    (p : {a,v} ∈ E) (jm : j ∈ C {a,v}) :
    bank E C ((a,v),some j) = side E C a v j := by
  have aj : a ≠ j := fun eq => disjoint_left.mp (w.avoid _ p) (by simp [← eq]) jm
  have vj : v ≠ j := fun eq => disjoint_left.mp (w.avoid _ p) (by simp [← eq]) jm
  obtain ⟨aa,va⟩ := patch_both C a v
  have q := three_formula (subset_univ (room E C a v j)) (mem_union_left _ aa)
    (mem_union_left _ (mem_union_right _ jm)) (mem_union_left _ va) aj
    (distinct c p) vj.symm
  have e : ((room E C a v j).card:ℚ)=(patch C {a,v}).card+(far E C {a,v} j:ℚ) := by
    unfold room far
    have i := card_union_add_card_inter (patch C {a,v}) (nbr E j)
    have jn := card_sdiff_add_card_inter (nbr E j) (patch C {a,v})
    rw [inter_comm] at jn
    exact_mod_cast (show (patch C {a,v} ∪ nbr E j).card = (patch C {a,v}).card +
        (nbr E j \ patch C {a,v}).card by omega)
  rw [bank,token,avg_mul,q,e]
  rfl

theorem pocket_bank (c : PairCover E T) (w : Tests E C) (p : {a,v} ∈ E) :
    pocket E C a v =
    headPay (patch C {a,v}).card (omitSet E a v).card +
      ∑ j ∈ C {a,v}, side E C a v j := by
  rw [pocket,reserve,sum_insert (by simp),head_bank c w p,
    sum_image (fun _ _ _ _ eq => Option.some.inj eq)]
  exact congrArg (_+·) (sum_congr rfl (fun _ jm => side_bank c w p jm))

theorem combined (c : PairCover E T) (w : Tests E C) (p : {a,v} ∈ E) :
    credit E C {a,v} = headPay (patch C {a,v}).card (omitSet E a v).card +
    headPay (patch C {a,v}).card (omitSet E v a).card +
    ∑ j ∈ C {a,v}, (side E C a v j + side E C v a j) := by
  rw [credit_pair _ _ (distinct c p),pocket_bank c w p,
    pocket_bank c w (show {v,a} ∈ E by rw [pair_comm];exact p),
    pair_comm v a,sum_add_distrib]
  ring

end Screening.Split.High
