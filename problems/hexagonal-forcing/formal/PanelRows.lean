import PanelMasks
import SmallTrees
import MarkFrame

/-! Keep the size, socket and one-sided cost for each supported
placement. A separate finite inspection proves coverage. -/
namespace Hex.Honey.Grow
open Finset
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}

def Panel.facts (H : List Pt) (s : Seat) (n : ℕ) (x : Panel) :=
  x.ok ∧ x.cells.Nodup ∧ x.cells.length=n ∧
  ∀ p ∈ without H (Seat.cap s), ∀ q ∈ x.cells, ¬(p=q ∨ Adj p q)

structure Board (H : List Pt) (s : Seat) (b n : ℕ) (L : List Panel) : Prop where
  basic : ∀ x ∈ L, x.facts H s n
  fit : ∀ x ∈ L, Limb (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b

theorem Board.far (z : Board H s b n L) (g : x ∈ L) :
    Apart (H.toFinset \ (Seat.cap s).toFinset) x.cells.toFinset := by
  rw [← without_set]
  exact apart_check (z.basic _ g).2.2.2

theorem Board.free (z : Board H s b n L) (g : x ∈ L) : Disjoint H.toFinset x.cells.toFinset :=
  disjoint_patch (z.fit _ g).clear (z.far g)

theorem Board.len (z : Board H s b n L) (g : x ∈ L) : x.cells.toFinset.card=n :=
  (List.toFinset_card_of_nodup (z.basic _ g).2.1).trans (z.basic _ g).2.2.1

def BoardLimbs (s : Seat) (b : ℕ) (L : List Panel) :=
  ∀ x ∈ L, Limb (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b

theorem BoardLimbs.add {j u v : ℕ} (q : Limb basePair.toFinset X.toFinset true b)
    (a : BoardLimbs s b L) : BoardLimbs s b (⟨turned s X,j,u,v⟩::L) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact q.turn s
  exact a _ e

theorem BoardLimbs.nil (s : Seat) (b : ℕ) : BoardLimbs s b [] := by simp [BoardLimbs]

def screenRow (H : List Pt) (s : Seat) (L : List Panel) (X : List Pt) : Mark → Bool
  | .block i j => bump (without H (Seat.cap s)) (turned s X) i j
  | .save n => decide ((L.map Panel.cells)[n]?=some (turned s X))

def Accepts (H : List Pt) (s : Seat) (W : Stock) (L : List Panel) :=
  ∀ X ∈ W, Apart (H.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset →
    ∃ x ∈ L, x.cells=turned s X

theorem accepts_of {W : Stock} (K : List Mark)
    (r : review (screenRow H s L) W K=true) : Accepts H s W L := by
  intro X m z
  obtain ⟨k,w⟩ := reviewed r m
  rw [← without_set] at z
  cases k with
  | block i j =>
    exact (bumped (X:=without H (Seat.cap s)) (Y:=turned s X) (i:=i) (j:=j) w z).elim
  | save j =>
    exact List.mem_map.mp (List.mem_of_getElem? (show (L.map Panel.cells)[j]?=some (turned s X)
      from of_decide_eq_true w))

end Hex.Honey.Grow

namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {i j : D.Area} {t : D.Gate} {c : Bool} {F : Chart c}
    {s : Seat} {H : List Pt}

theorem read_panel {S W : Stock} {V : List Grow.Panel} (h : D.Trim t) (n : D.JoinAt j i t)
    (m : D.clip j=H.toFinset.image F.f) (v : D.Display j t F s)
    (b : D.BranchList i t S) (w : TailList S W) (p : Accepts H s W V) :
    ∃ z ∈ V, D.wing j i t=z.cells.toFinset.image F.f := by
  obtain ⟨L,r,y⟩ := D.wing_in_frame h n v b w
  have a : Apart (H.toFinset \ (Seat.cap s).toFinset) (turned s L).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← m,← v.2,← y]
    exact D.wing_far n.sep n.near n.parent
  obtain ⟨z,x,e⟩ := p _ r a
  exact ⟨z,x,by rw [e,y]⟩

end Hex.Honey.World
