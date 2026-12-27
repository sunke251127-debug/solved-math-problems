import MenuTypes

/-! Some rows survive all discounts. Rows with just one active
terminal still retain at least one seventh of the original weight. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}

noncomputable def sparse (i : D.Area) :=
  (D.rows i).filter fun s => ∀ t ∈ D.joint i, ∀ u ∈ D.joint i, D.lit t s → D.lit u s → t=u

def MiddleRows (i : D.Area) :=
  6*(D.cold i).card+(D.sparse i).card ≥ 111 ∧
  ∃ e, 140+12*e ≤ 7*(D.rows i).card ∧ ∀ t ∈ D.joint i, (D.hot i t).card ≤ e

end Hex.Honey.World

namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
variable {m n k : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}


def light (L : List Tag) (P : List (Fin m × Bool)) :=
  (L.filter fun v => P.all fun p =>
    !fires p v || P.all fun q => !fires q v || p.1 == q.1).length

theorem Menu.light_count (a : Menu R n L P) (K : D.Key i R.rel c)
    (w : ∀ t ∈ D.joint i, K.flag t ∈ P) : light L P ≤ (D.sparse i).card := by
  let b := fun f => ∀ p ∈ P, Lit f p → ∀ q ∈ P, Lit f q → p.1=q.1
  let S := (D.rows i).filter fun s => ∃ f, OrderStates R.rel f ∧ K.row f=s ∧ b f
  have h : S.card=light L P := by
    refine a.row_count K _ _ (filter_subset ..) ?_
    intro v l
    have g := Tag.order (a.rows.ok _ l)
    simp only [S,mem_filter,K.row_ok g,true_and,K.row_inj.eq_iff,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true',fires,beq_eq_false_iff_ne,beq_iff_eq]
    constructor
    · intro r
      refine ⟨_,g,rfl,fun p x d q y e => ?_⟩
      exact ((r p x).resolve_left (fun z => z d) q y).resolve_left fun z => z e
    rintro ⟨f,_,rfl,d⟩ p x
    by_cases t : Lit (value m v.a) p
    · right
      intro q y
      by_cases r : Lit (value m v.a) q
      · exact .inr (d _ x t _ y r)
      exact .inl r
    exact .inl t
  rw [← h]
  apply card_le_card
  intro s v
  obtain ⟨y,f,_,rfl,d⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨y,fun t u x z r q =>
    K.flag_inj u z (d _ (w t u) ((K.row_lit u).mp r) _ (w x z) ((K.row_lit z).mp q))⟩

def middleTest (L : List Tag) (P : List (Fin m × Bool)) (e : ℕ) :=
  6*quiet L P+light L P ≥ 111 ∧ 140+12*e ≤ 7*L.length ∧ ∀ p ∈ P, one L p ≤ e

def MidRule (B : List Pt) :=
  ∀ {D : World} {i : D.Area}, (D.sector i).Compact → D.Separated →
    Congruent B.toFinset (D.clip i) → D.MiddleRows i

variable {B : List Pt} {e : ℕ}

theorem Verified.full_flag (a : Verified B R 0 L P) (K : D.Key i R.rel c)
    (d : D.Separated) (t) (m : t ∈ D.joint i) : K.flag t ∈ P :=
  a.keep ⟨K.flag_end d (D.at_joint.mp m).1,fun _ _ _ => Nat.zero_le _⟩

theorem Verified.mid (a : Verified B R 0 L P) (z : middleTest L P e) : MidRule B := by
  rintro D i h d ⟨c,F,y⟩
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key h C F y.symm
  have w := a.full_flag K d
  refine ⟨z.1.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (a.off K w))
    (a.light_count K w)),e,by rw [a.size K];exact z.2.1,?_⟩
  exact fun _ h => (a.lit K h).le.trans (z.2.2 _ (w _ h))

theorem Verified.quiet_hub (a : Verified B R 0 L P) (z : 6 ≤ quiet L P)
    (h : (D.sector i).Compact) (d : D.Separated) (m : Congruent B.toFinset (D.clip i)) :
    6 ≤ (D.cold i).card := by
  obtain ⟨_,F,y⟩ := m
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key h C F y.symm
  exact z.trans (a.off K (a.full_flag K d))

end Hex.Honey.Charge
