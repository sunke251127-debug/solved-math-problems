import ThreeCatalog
import Roster12

/-! Combine panels without expanding a list of completed shapes. Equal three-unit centre tiles are recovered from the smaller catalogue. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}

variable {W F C G H : Finset Pt} {a e : Trio} {I J' : List Trio} {P : List Pose}


theorem best3_fixed (u : D ∈ bests3) (v : E ∈ bests3) (e : Congruent D.toFinset E.toFinset) :
    D=E := by
  obtain ⟨i,rfl⟩ := List.get_of_mem u
  obtain ⟨j,rfl⟩ := List.get_of_mem v
  have f := (catalogue3.2.2 _).mp (catalogue3.2.1 _ (List.get_mem _ j))
  exact congrArg _ (f.unique e (Congruent.refl _))

structure Pack3 where
  base : List Pt
  seats : List Trio
  stock : Stock
  count : ℕ

def bind3 (D : List Pt) (I : List Trio) (l : List Group3) (n : ℕ) : Pack3 :=
  ⟨D,I,l.flatMap Group3.stock,n⟩

structure Exact3 (p : Pack3) : Prop where
  valid : p.base ∈ bests3
  anchor : ∀ E ∈ p.stock, ForkAnchor E.toFinset p.base.toFinset
  apart : p.stock.Pairwise Distinct
  cover : ∀ a ∈ p.seats, TriJoin p.stock p.base a
  size : p.stock.length=p.count

theorem bind3_exact {l : List Group3}
    (b : D ∈ bests3) (h : AllTurns D P) (z : ∀ p ∈ l, Correct3 D p)
    (f : l.map Group3.positions=I) (g : I.Pairwise (Split3 P))
    (d : (l.map Group3.number).sum=n) : Exact3 (bind3 D I l n) := by
  subst I
  refine ⟨b,?_,?_,?_,?_⟩
  · intro E r
    obtain ⟨p,i,t⟩ := List.mem_flatMap.mp r
    exact ((z p i).mark E t).anchor
  · refine List.pairwise_flatMap.mpr ⟨fun p i => (z p i).apart,?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp g)
    intro p q i j w E e J u
    exact ((z _ i).mark _ e).apart ((z _ j).mark _ u) h w
  · intro a i
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp i
    exact carry3 (z p m).joins fun _ t => List.mem_flatMap.mpr ⟨_,m,t⟩
  change (l.flatMap Group3.stock).length=n
  rw [List.length_flatMap,← d]
  exact congrArg List.sum (List.map_congr_left fun _ i => (z _ i).size)

variable {p₀ q₀ : Pack3} {l : List Pack3}

theorem Exact3.rigid (p : Exact3 p₀) (q : Exact3 q₀) (i : E ∈ p₀.stock) (j : J ∈ q₀.stock)
    (t : Congruent E.toFinset J.toFinset) : p₀.base=q₀.base := by
  obtain ⟨c,F,d⟩ := t
  exact best3_fixed p.valid q.valid ⟨c,F,(p.anchor _ i).move (q.anchor _ j) d⟩

theorem Exact3.extend (p : Exact3 p₀) (i : p₀ ∈ l) :
    ∀ a ∈ p₀.seats, TriJoin (l.flatMap Pack3.stock) p₀.base a :=
  fun _ j => carry3 (p.cover _ j) fun _ k => List.mem_flatMap.mpr ⟨_,i,k⟩

theorem count3 (z : ∀ p ∈ l, Exact3 p) (h : (l.map Pack3.base).Nodup)
    (c : ∀ A, Class12 .fork6 A → Within (l.flatMap Pack3.stock) A)
    (d : (l.map Pack3.count).sum=n) : CountsClasses (Class12 .fork6) n := by
  have u : Roster (Class12 .fork6) (l.flatMap Pack3.stock) := by
    refine ⟨?_,List.pairwise_flatMap.mpr ⟨fun p i => (z p i).apart,?_⟩,c⟩
    · intro E i
      obtain ⟨p,j,w⟩ := List.mem_flatMap.mp i
      exact ((z p j).anchor _ w).classify
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp h)
    exact fun i j m E x J y e => m ((z _ i).rigid (z _ j) x y e)
  apply u.number (fun e x => e.class12 x)
  rw [List.length_flatMap,← d]
  exact congrArg List.sum (List.map_congr_left fun _ i => (z _ i).size)

end Saddle
end Grow
end Hex.Honey
