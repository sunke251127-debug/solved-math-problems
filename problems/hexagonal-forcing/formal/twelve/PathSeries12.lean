import PathSheet12
import Fold3

/-! A two-column catalogue. Keep both sets of counts separate, with one cross-column proof at each seat pair. -/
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

variable {W F C G H : Finset Pt} {a e : Seat × Seat} {P : List Pose}
  {I J' : List (Seat × Seat)} {V₁ V₂ : Stock}


structure PathSeries where
  stock : Bool → Stock
  amount : Bool → ℕ

structure StrictSeries (p : PathSeries) : Prop where
  apart : ∀ b, (p.stock b).Pairwise Distinct
  cross : ∀ E ∈ p.stock false, ∀ J ∈ p.stock true, Distinct E J
  size : ∀ b, (p.stock b).length=p.amount b

theorem series_pairs {α : Type} {l : List α} {f : α → α → Prop}
    {p q : α} (v : l.Pairwise f) (i : p ∈ l) (j : q ∈ l) : p=q ∨ f p q ∨ f q p := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨w,t⟩ := List.pairwise_cons.mp v
    rcases List.mem_cons.mp i with rfl|i' <;> rcases List.mem_cons.mp j with rfl|j'
    · exact .inl rfl
    · exact .inr (.inl (w _ j'))
    · exact .inr (.inr (w _ i'))
    exact ih t i' j'

variable {α : Type} {l : List α} {f : α → α → Prop} {p : α → PathSeries}

def PathSeries.sum (p : α → PathSeries) (l : List α) (d : Bool → ℕ) : PathSeries :=
  ⟨fun b => l.flatMap fun x => (p x).stock b,d⟩

theorem series_sum {d : Bool → ℕ} (v : l.Pairwise f)
    (h : ∀ x ∈ l, StrictSeries (p x))
    (u : ∀ x y, x ∈ l → y ∈ l → f x y → ∀ b c, ∀ E ∈ (p x).stock b,
      ∀ J ∈ (p y).stock c, Distinct E J)
    (n : ∀ b, (l.map (fun x => (p x).amount b)).sum=d b) :
    StrictSeries (PathSeries.sum p l d) := by
  refine ⟨?_,?_,?_⟩
  · intro b
    refine List.pairwise_flatMap.mpr ⟨fun x i => (h x i).apart b,?_⟩
    exact List.Pairwise.imp_of_mem (fun {x y} i j e => u x y i j e b b) v
  · intro E i J j
    obtain ⟨x,r,t⟩ := List.mem_flatMap.mp i
    obtain ⟨y,s,w⟩ := List.mem_flatMap.mp j
    rcases series_pairs v r s with rfl|z|z
    · exact (h x r).cross E t J w
    · exact u x y r s z false true E t J w
    exact fun e => u y x s r z true false J w E t (Congruent.symm e)
  intro b
  change (l.flatMap (fun x => (p x).stock b)).length=d b
  rw [List.length_flatMap,← n]
  exact congrArg List.sum (List.map_congr_left fun x i => (h x i).size b)

structure Track where
  seats : Seat × Seat
  series : PathSeries

structure GoodTrack (D : List Pt) (V₁ V₂ : Stock) (c : Track) : Prop where
  strict : StrictSeries c.series
  mark : ∀ b, ∀ E ∈ c.series.stock b, PathTag E.toFinset D c.seats
  covers : ∀ b, JoinsAt (c.series.stock b) D c.seats.1 c.seats.2 addW (listArm V₁ V₂ b)

def track (D : List Pt) (a : Seat × Seat) (L M N : List Panel) (n k : ℕ) : Track :=
  ⟨a,fun b => layouts false D L (listArm M N b),fun b => if b then k else n⟩

theorem good_track (w : PathSheet D a L P) (d : DoubleShelf D a.2 V₁ V₂ M N)
    (q : countRows false L M=n) (r : countRows false L N=k) :
    GoodTrack D V₁ V₂ (track D a L M N n k) := by
  refine ⟨⟨fun b => w.separated (d.read b).1.board (d.read b).2,?_,?_⟩,?_,?_⟩
  · exact fun _ i _ j => w.cross d i j
  · intro b
    cases b
    · exact (rows_length _ _ _ _).trans q
    exact (rows_length _ _ _ _).trans r
  · exact fun b _ i => w.tags (d.read b).1.board i
  exact fun b => w.cover (d.read b).1

end Saddle
end Grow
end Hex.Honey
