import SixteenMotions

/-! Signatures with a symmetry label. Each describes an actual directed tree read in every perfect matching. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open PointGroup
namespace Census16
variable {r : ℕ} {b s e : Bool} {u : PointGroup.Label}

open World

def Presented (A : Finset Pt) (x : Branch16) :=
  Optimal A 16 ∧ ∀ D : World, D.A=A → ∃ r : D.Area, D.gap r=1 ∧ Formation16 r x

theorem presented_iff (A : Finset Pt) (x : Branch16) :
    Presented A x ↔ HasRow16 A x.code := by
  constructor
  · rintro ⟨a,y⟩
    obtain ⟨M,v⟩ := a.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,v⟩
    obtain ⟨r,g,j⟩ := y D rfl
    exact ⟨a,D,rfl,r,g,j.signature⟩
  intro w
  refine ⟨w.1,fun D e => ?_⟩
  subst A
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=3) w.1
  have z : HasRow16 D.A (D.rootData r) := ⟨w.1,D,rfl,r,g,rfl⟩
  exact ⟨r,g,(formation_iff w.1 g _).mpr (z.same w (Congruent.refl _))⟩

abbrev Pair := Branch16 × PointGroup.Label

def IsPair (A : Finset Pt) (x : Pair) :=
  HasRow16 A x.1.code ∧ HasLabel A x.2

def listedPairs : List Pair :=
  [(.four,plain),(.evenSix,plain),(.chainSix,plain),(.forkSix,plain),
   (.directSix,plain),(.indirectSix,plain),(.starSix,plain),(.chainEight,plain),
   (.forkEight,plain),(.pairEight,plain),(.starEight,plain),(.evenSix,rotation),
   (.evenSix,reflection),(.starSix,rotation),(.starSix,reflection)]

theorem fifteen : listedPairs.Nodup ∧ listedPairs.length=15 := by decide +kernel

theorem possible (t : Branch16) (v : PointGroup.Label) :
    (t,v) ∈ listedPairs ↔
    v=plain ∨ (t=.evenSix ∨ t=.starSix) ∧ (v=rotation ∨ v=reflection) := by
  cases t <;> simp [listedPairs]

theorem IsPair.legal {x : Pair} (b : IsPair A x) : x ∈ listedPairs := by
  obtain ⟨t,w⟩ := x
  rw [possible]
  change HasRow16 A t.code ∧ HasLabel A w at b
  obtain ⟨h,d⟩ := b
  have m := motion_list h.1 d
  by_cases v : Asymmetric A
  · exact .inl (same_label d (plain_of_rigid h.1 v))
  rcases m with p|p
  · exact .inl p
  have g := h.sym v
  exact .inr ⟨g.imp (fun z => Branch16.injects z) (fun z => Branch16.injects z),p⟩

theorem IsPair.only {x y : Pair} (p : IsPair A x) (q : IsPair A y) : x=y :=
  Prod.ext (Branch16.injects (p.1.same q.1 (Congruent.refl _))) (same_label p.2 q.2)

theorem partition : Optimal A 16 ↔ ∃! x, x ∈ listedPairs ∧ IsPair A x := by
  constructor
  · intro a
    obtain ⟨M,t⟩ := a.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,t⟩
    obtain ⟨r,g,_⟩ := D.unique_gap (n:=3) a
    obtain ⟨z,l⟩ := formation_sixteen (D:=D) a g
    obtain ⟨r,b,s,e,v⟩ := grid_complete A
    have p : IsPair A (z,r,b,s,e) := ⟨⟨a,D,rfl,_,g,l.signature⟩,v⟩
    exact ⟨_,⟨p.legal,p⟩,fun _ w => w.2.only p⟩
  rintro ⟨_,⟨_,p⟩,_⟩
  exact p.1.1

end Census16

end Hex.Honey
