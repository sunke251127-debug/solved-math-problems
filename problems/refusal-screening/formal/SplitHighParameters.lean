import SplitHighLocal
import SplitHighLeaves

/-! The two numerical assertions left after the graph argument. Sizes are
integers and all costs are rational. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


structure Frame (t c B h w : ℕ) : Prop where
  order : 4 ≤ t
  cap : 2 ≤ c
  side : 2*c ≤ t+1
  max : B+1=t+c
  floor : 1 ≤ w
  top : w ≤ c
  patch : h+w=t+c+1

structure Regular (t c h d D X Y Z : ℕ) : Prop where
  min : 2 ≤ d
  sorted : d ≤ D
  fits : X+1 ≤ d
  up : Y+d=X+D
  left : X+Z+D+1=h
  right : Y+Z+d+1=h
  split : (t < d+D ∧ 1 ≤ X) ∨ c*t ≤ c*D+Y

structure Pendant (t c h w D L Z : ℕ) : Prop where
  centre : 2 ≤ D
  low : 1 ≤ L
  top : L ≤ D
  rest : Z+D+1=h
  charge : c*t+c+1 ≤ c*D+L+w

def DualTest : Prop :=
  ∀ {t c B h w d D X Y Z : ℕ}, Frame t c B h w → Regular t c h d D X Y Z →
    let b := (peak t c:ℚ)*twoCost B h d D X Y Z
    let a := (w:ℚ)+1/d+1/D
    a ≤ b ∧ (b ≤ a → d=t ∧ D=t ∧ w=c)

def LeafTest : Prop :=
  ∀ {t c B h w D L Z : ℕ}, Frame t c B h w → Pendant t c h w D L Z →
    (w:ℚ)+1+1/D < (peak t c:ℚ)*oneCost B h D L Z

theorem padded [Fintype α] (q : Candidate E T m t c) (v : t+1 ≤ (supp E).card) :
    ∃ C, Panel E T C (t+c-1) ∧
      ∀ e ∈ E, ∃ w, Frame t c (t+c-1) (patch C e).card w ∧ m e ≤ w := by
  have ht := q.ht
  have hc := q.hc
  have data : ∀ e ∈ E, ∃ R : Finset α, Disjoint e R ∧ Meets (E.erase e) R ∧
      t-1 ≤ R.card ∧ R.card + m e ≤ t+c-1 := by
    intro e p
    obtain ⟨W,cost,n,hit⟩ := q.graph.tests _ p
    have a : W ⊆ univ \ e :=
      fun x xm => mem_sdiff.mpr ⟨mem_univ x,fun h => disjoint_left.mp n h xm⟩
    have z := card_sdiff_add_card_eq_card (subset_univ e)
    have u := card_le_card (subset_univ (supp E))
    have i := (q.graph.shape _ p).1
    have b := q.cap e p
    obtain ⟨R,s,y,r⟩ := exists_subsuperset_card_eq a (le_max_right (t-1) W.card)
      (by have := card_le_card a;omega)
    exact ⟨R,disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (y k)).2 h),
      hit.up s,by omega,by omega⟩
  choose! C z w a b using data
  have g : Tests E C := ⟨z,w⟩
  have u (e : Finset α) (p : e ∈ E) : t+1 ≤ (patch C e).card ∧
      (patch C e).card + m e ≤ t+c+1 := by
    rw [patch_size q.graph.shape g p]
    have := a _ p
    have := b _ p
    omega
  refine ⟨C,⟨q.graph.shape,g,fun e p => ?_,fun e p => ?_⟩,fun e p => ?_⟩
  · have := u e p
    omega
  · have := u e p
    have := q.graph.positive _ p
    omega
  · have := u e p
    have := q.graph.positive _ p
    exact ⟨t+c+1-(patch C e).card,⟨ht,hc,q.high,by omega,by omega,by omega,by omega⟩,
      by omega⟩

theorem regular_data (q : Candidate E T m t c) {B : ℕ} (p : Panel E T C B)
    (n : {a,v} ∈ E) (o : deg E a ≤ deg E v) (ad : 2 ≤ deg E a) :
    Regular t c (patch C {a,v}).card (deg E a) (deg E v)
      (arm E a v).card (arm E v a).card (vacant E C a v).card := by
  have r := stem p.cover (show {v,a} ∈ E by rw [pair_comm]; exact n)
  rw [show common E v a = common E a v by unfold common; rw [inter_comm]] at r
  have u := stem p.cover n
  have z := vacant_count p.tests n
  exact ⟨ad,o,by omega,by omega,by omega,by omega,restriction q n o ad⟩

theorem leaf_data (q : Candidate E T m t c) {B w : ℕ} (p : Panel E T C B)
    (n : {a,v} ∈ E) (ad : deg E a=1) (mw : m {a,v} ≤ w) :
    Pendant t c (patch C {a,v}).card w (deg E v)
      (leaves E v).card (vacant E C a v).card := by
  obtain ⟨h,u,x,y⟩ := leaf_restriction q n ad
  have r := stem p.cover (show {v,a} ∈ E by rw [pair_comm];exact n)
  rw [show common E v a = common E a v by unfold common;rw [inter_comm]] at r
  have z := vacant_count p.tests n
  exact ⟨h,u,x,by omega,by omega⟩

end Screening.Split.High
