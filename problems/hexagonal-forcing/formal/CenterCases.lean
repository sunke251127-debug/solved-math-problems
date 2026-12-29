import WideCover
import Booklet
import Sandwich

/-! Recover the marked central tile, up to a global chart and exchange
of the two sides. A certified row has intrinsic geometric meaning. -/
namespace Hex.Honey
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A : Finset Pt} {X : List Pt} {s t : Seat}

namespace Grow

structure CenterCase where
  base : List Pt
  west : Seat
  east : Seat
  shapes : Stock
  tags : List ℤ
  count : ℕ

def CenterCase.Test (u : CenterCase) :=
  Tagged u.shapes u.tags 11 ∧ u.tags.length=u.count ∧
    JoinsAt u.shapes u.base u.west u.east addW addW

theorem CenterCase.of_book {B : Stock} {v : List ℤ} {b : Buck 6} {n : ℕ}
    (h : LabelBook B v b n) (w : JoinsAt B X s t addW addW) :
    CenterCase.Test ⟨X,s,t,B,v,n⟩ := ⟨h.chart,h.size,w⟩

end Grow

def World.Recognizes (D : World) (r : CenterCase) :=
  ∃ j, D.MiddleNode j ∧ ∃ t ∈ D.joint j, ∃ u ∈ D.joint j, t ≠ u ∧
    ∃ c, ∃ F : Chart c, D.clip j=r.base.toFinset.image F.f ∧
      D.Display j t F r.west ∧ D.Display j u F r.east

variable {L : List CenterCase} {r y : CenterCase}

theorem World.recognize_within (D : World) (a : Optimal D.A 11)
    (h : r.Test) (b : D.Recognizes r) : Within r.shapes D.A := by
  obtain ⟨j,m,t,p,u,q,n,c,F,e,g,v⟩ := b
  have z := (D.eleven_center a).1
  obtain ⟨x⟩ := D.middle_arm a z m p
  obtain ⟨y⟩ := D.middle_arm a z m q
  exact D.wide_layout a z m x y n e g v h.2.2

namespace Grow

def CenterCase.Family (r : CenterCase) (A : Finset Pt) :=
  Optimal A 11 ∧ ∃ D : World, D.A=A ∧ D.Recognizes r

structure CaseTable (L : List CenterCase) : Prop where
  test : ∀ r ∈ L, r.Test
  keys : (L.flatMap CenterCase.tags).Nodup
  complete : ∀ D : World, Optimal D.A 11 → ∃ r ∈ L, D.Recognizes r

theorem CenterCase.Test.key (h : r.Test) (w : Within r.shapes A) :
    (((Angular.combined A).toNat % 2147483647 : ℕ) : ℤ) ∈ r.tags := by
  obtain ⟨B,m,t⟩ := w
  rw [← h.1.key,← t.short,← short_exact (h.1.valid _ m).2]
  exact List.mem_map_of_mem m

theorem unique_case {x : ℤ} (n : (L.flatMap CenterCase.tags).Nodup)
    (a : r ∈ L) (b : y ∈ L) (p : x ∈ r.tags) (q : x ∈ y.tags) : r=y := by
  induction L with
  | nil => contradiction
  | cons i L ih =>
    rw [List.flatMap_cons,List.nodup_append] at n
    rcases List.mem_cons.mp a with ra|ma <;> rcases List.mem_cons.mp b with rb|mb
    · exact ra.trans rb.symm
    · subst r
      exact (n.2.2 _ p _ (List.mem_flatMap.mpr ⟨_,mb,q⟩) rfl).elim
    · subst y
      exact (n.2.2 _ q _ (List.mem_flatMap.mpr ⟨_,ma,p⟩) rfl).elim
    exact ih n.2.1 ma mb

namespace CaseTable
variable (h : CaseTable L)
include h

theorem recover (m : r ∈ L) (D : World) (a : Optimal D.A 11) :
    D.Recognizes r ↔ Within r.shapes D.A := by
  refine ⟨D.recognize_within a (h.test r m),fun w => ?_⟩
  obtain ⟨y,p,q⟩ := h.complete D a
  have eq := unique_case h.keys m p ((h.test _ m).key w)
    ((h.test _ p).key (D.recognize_within a (h.test _ p) q))
  exact eq.symm ▸ q

theorem unique (D : World) (a : Optimal D.A 11) :
    ∃! r, r ∈ L ∧ D.Recognizes r := by
  obtain ⟨r,m,t⟩ := h.complete D a
  refine ⟨r,⟨m,t⟩,?_⟩
  rintro y ⟨p,q⟩
  exact unique_case h.keys p m ((h.test _ p).key ((h.recover p D a).mp q))
    ((h.test _ m).key ((h.recover m D a).mp t))

theorem membership (m : r ∈ L) : r.Family A ↔ Within r.shapes A := by
  constructor
  · rintro ⟨a,D,rfl,t⟩
    exact (h.recover m D a).mp t
  intro w
  have a : Optimal A 11 := by
    obtain ⟨B,c,p⟩ := w
    exact p.convey ((h.test r m).1.valid _ c).1
  obtain ⟨M,t⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,t⟩
  exact ⟨a,D,rfl,(h.recover m D a).mpr w⟩

theorem counted (m : r ∈ L) :
    ∃ F : Fin r.count → Finset Pt, Represents r.Family F := by
  have v := (h.test _ m).1
  have n := (List.nodup_flatMap.mp h.keys).1 _ m
  rw [← v.key] at n
  have g : r.count=r.shapes.length := by rw [← (h.test _ m).2.1,← v.key,List.length_map]
  rw [g]
  refine ⟨fun i => (r.shapes.get i).toFinset,?_⟩
  apply separated_complete
  · intro A B t u
    exact (h.membership m).mpr (((h.membership m).mp u).change t)
  · intro i
    exact (h.membership m).mpr ⟨_,List.get_mem _ i,Congruent.refl _⟩
  · intro i j u
    have eq : shortKey (r.shapes.get i)=shortKey (r.shapes.get j) := by
      rw [short_exact (v.valid _ (List.get_mem _ i)).2,short_exact (v.valid _ (List.get_mem _ j)).2]
      exact congrArg Nat.cast u.short
    apply Fin.ext
    apply (n.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using eq
  intro A p
  obtain ⟨B,b,w⟩ := (h.membership m).mp p
  obtain ⟨i,rfl⟩ := List.get_of_mem b
  exact ⟨i,w⟩

end CaseTable
end Grow
end Hex.Honey
