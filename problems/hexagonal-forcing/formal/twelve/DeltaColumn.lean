import DeltaMargin
import DeltaCases

/-! Transport actual signed side measurements from a finite seed to every right extension. No new trivalent contacts are assumed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World
variable {A B C X : Finset Pt} {x y p o : Pt} {k : ℕ} {D : World} {t : D.Gate}
open Pendants Frontier Books.Sections

theorem copied {h n m d : ℕ} {T : QuotientData h n m d}
    {R : Matrix m} {L : List Pt}
    (a : Optimal D.A k) (v : TrineCopy T L R o D) :
    Rightward L.toFinset D.A o := by
  have y := v.inside
  have b := v.left
  rw [v.sites] at y b
  exact ⟨fun _ z => y _ z,b,(flat_iff_holeFree.mpr a.1).linked⟩

theorem recorded (d : 3≤k) (a : Optimal D.A k) (e : D.room t.val=X)
    (w : x ∈ X) (z : p ∈ spots D.A X) :
    (component (D.A.erase p) x).card-2 ∈ D.widths t := by
  subst X
  have m : Contact D.A (D.room t.val) p := ⟨pattern_here (by omega) a t,z⟩
  rw [m.component d a w]
  obtain ⟨i,u,r,l⟩ := m.recover d a
  have v : x ∈ D.room u.val := by rwa [r]
  have y : t=u := D.terminals.unique_cell w v
  subst u
  have h := l.member
  apply Multiset.mem_map.mpr
  refine ⟨i,h,?_⟩
  obtain ⟨_,_,U,V,b,s⟩ := l
  have j := one_volume d a h (D.breadth_hit d a h)
    (show Holds D i t (basin D.A (D.room t.val) p).card from ⟨U,V,b,congrArg Finset.card s⟩)
  omega

def Sample (A X : Finset Pt) (o p x : Pt) (u : List Pt) (g : Bool) (m : ℕ) :=
  x ∈ X ∧ p ∈ spots A X ∧ x ∈ u ∧ Closed (A.erase p) u ∧ u.length=m+2 ∧
    ∀ y ∈ A, o.1≤y.1 → (y ∈ u ↔ g=true)

instance (A X o p x u g m) : Decidable (Sample A X o p x u g m) := by
  unfold Sample
  infer_instance

theorem Sample.keep {u : List Pt} {g : Bool} {m : ℕ}
    (v : Sample A X o p x u g m) (h : Rightward A D.A o)
    (d : 3≤k) (a : Optimal D.A k) (e : D.room t.val=X) :
    m + (if g then D.A.card-A.card else 0) ∈ D.widths t := by
  obtain ⟨b,c,f,q,j,l⟩ := v
  obtain ⟨hp,z⟩ := mem_inter.mp c
  have y := recorded d a e b (mem_inter.mpr ⟨h.sub hp,z⟩ : p ∈ spots D.A X)
  have i := List.mem_toFinset.mpr f
  have s := q.full i
  have w : x ∈ A.erase p := q.2.2.1 x f
  have n : u.toFinset.card=m+2 := (List.toFinset_card_of_nodup q.1).trans j
  cases g
  · have m' : ∀ y ∈ u.toFinset, y.1<o.1 := by
      intro y t
      have r := List.mem_toFinset.mp t
      have v := (mem_erase.mp (q.2.2.1 y r)).2
      exact lt_of_not_ge fun a => Bool.false_ne_true ((l y v a).mp r)
    rw [h.fixed w s m',n,Nat.add_sub_cancel] at y
    simpa using y
  have m' : ∀ y ∈ A, o.1≤y.1 → y ∈ u.toFinset :=
    fun _ v z => List.mem_toFinset.mpr ((l _ v z).mpr rfl)
  have r : Disjoint u.toFinset (D.A \ A) := by
    refine disjoint_left.mpr fun z a b => (mem_sdiff.mp b).2 ?_
    exact (mem_erase.mp (q.2.2.1 _ (List.mem_toFinset.mp a))).2
  rw [h.large hp w s m',card_union_of_disjoint r,n,card_sdiff_of_subset h.sub] at y
  rw [show m+2+(D.A.card-A.card)-2=m+(D.A.card-A.card) by omega] at y
  exact y

end Shores.Delta
end Hex.Honey
