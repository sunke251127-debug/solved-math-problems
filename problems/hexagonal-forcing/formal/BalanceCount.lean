import Masks
/-! In a balanced disk, the two colours have equal counts for each
vertex type. This also proves that both colours have exposed vertices. -/
namespace Hex.Honey
open Finset
variable {A : Finset Pt} {p : Pt} {v : V}
def half (A : Finset Pt) (c : Bool) := (colour (verts A) c).card
def cap (A : Finset Pt) (c : Bool) := (colour (apex A) c).card
def deep (A : Finset Pt) (c : Bool) := (colour (buried A) c).card
def Balanced (A : Finset Pt) := half A true=half A false

theorem three (m : p ∈ A) (c : Bool) :
    (corners p ∩ colour (verts A) c).card=3 := by
  have a : visits (colour (verts A) c) p = fun i => decide (tint i=c) := by
    funext i
    simp [visits,in_colour,has_vertex m]
  rw [visits_six,a]
  exact (show ∀ t : Bool, six (fun i => decide (tint i=t))=3 by decide +kernel) _

theorem halfHands (A : Finset Pt) (c : Bool) :
    (edges A).card+cap A c = 3*half A c := by
  have a := load_card (edges A) (verts A) c
  rw [load_all] at a
  have t (v) (m : v ∈ colour (verts A) c) :
      net.degree (edges A) v + (if starV A v=1 then 1 else 0)=3 := by
    rw [vertex_degree (in_colour.mp m).1]
    split <;> decide
  have r := sum_congr (s₁:=colour (verts A) c) rfl t
  have x : (colour (verts A) c).filter (fun v => starV A v=1)=colour (apex A) c := by
    ext; simp only [mem_filter,apex,colour];tauto
  rw [sum_add_distrib,← count_sum,x,← a,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at r
  exact r

theorem halfTrio (A : Finset Pt) (c : Bool) :
    3*A.card+half A c=(edges A).card+deep A c := by
  have a := load_card (edges A) (verts A) c
  rw [load_all] at a
  have z := star_sum A (colour (verts A) c)
  rw [sum_congr (s₁:=A) rfl (fun _ m => three m c),sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at z
  have t (v) (m : v ∈ colour (verts A) c) :
      starV A v+1=net.degree (edges A) v + if starV A v=3 then 1 else 0 := by
    have q := (in_colour.mp m).1
    rw [vertex_degree q]
    have := star_pos.mpr q
    have := star_limit A v
    split_ifs <;> omega
  have r := sum_congr (s₁:=colour (verts A) c) rfl t
  have x : (colour (verts A) c).filter (fun v => starV A v=3)=colour (buried A) c := by
    ext; simp only [mem_filter,buried,colour];tauto
  rw [sum_add_distrib,sum_add_distrib,← count_sum,x,← a,z,sum_const,nsmul_eq_mul,
    Nat.cast_id,mul_one] at r
  exact r

theorem Balanced.counts (bal : Balanced A) (f : Flat A) (c : Bool) :
    cap A c+(A.card-1)=half A c ∧ 3*A.card=half A c+(A.card-1)+deep A c ∧
    (buried A).card=2*deep A c ∧ 3 ≤ cap A c ∧ cap A c+deep A c=A.card+2 := by
  have a := colour_split (verts A)
  change half A true+half A false=_ at a
  have b := colour_split (buried A)
  change deep A true+deep A false=_ at b
  have h := f.euler
  have n := card_pos.mpr f.non
  have g := halfHands A c
  have k := halfTrio A c
  have t := halfTrio A true
  have r := halfTrio A false
  have sub : cap A c+deep A c ≤ half A c := by
    have dis : Disjoint (colour (apex A) c) (colour (buried A) c) := by
      rw [disjoint_left]
      intro v l m
      have u := in_apex.mp (in_colour.mp l).1
      have w := in_buried.mp (in_colour.mp m).1
      omega
    have incl : colour (apex A) c ∪ colour (buried A) c ⊆ colour (verts A) c :=
      union_subset (filter_subset_filter _ (filter_subset ..))
        (filter_subset_filter _ (filter_subset ..))
    exact (card_union_of_disjoint dis).ge.trans (card_le_card incl)
  unfold Balanced at bal
  cases c <;> omega

theorem Balanced.span (bal : Balanced A) (f : Flat A) (c : Bool) :
    spanE A+1=A.card+2*deep A c := by
  have a := (bal.counts f c).2.2.1
  have b := chi_span A
  have z := f.chi_eq
  omega
theorem Balanced.opposite (bal : Balanced A) (f : Flat A) (c : Bool) :
    deep A (!c)=deep A c := by
  have a := (bal.counts f c).2.2.1
  have b := (bal.counts f (!c)).2.2.1
  omega
end Hex.Honey
