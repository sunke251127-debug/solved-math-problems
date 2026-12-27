import SharedFrame
import TwoLeaf

/-! Row-by-row certificates for finite attachment tests. Rejected rows
carry the two indices where the separation condition fails. -/
namespace Hex.Honey.Grow
open Finset

def review {α β : Type} (check : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::s, b::t => check a b && review check s t
  | _,_ => false

theorem reviewed {α β : Type} {check : α → β → Bool} {S : List α} {T : List β}
    (y : review check S T=true) {a : α} (m : a ∈ S) : ∃ z, check a z=true := by
  induction S generalizing T with
  | nil => simp at m
  | cons x s ih =>
    cases T with
    | nil => simp [review] at y
    | cons z t =>
      obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp y
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨z,v⟩
      exact ih w u

def bump (X Y : List Pt) (i j : ℕ) : Bool :=
  match X[i]?, Y[j]? with
  | some p, some q => decide (p=q ∨ Adj p q)
  | _,_ => false

theorem bumped {X Y : List Pt} {i j : ℕ} (z : bump X Y i j=true) :
    ¬ Apart X.toFinset Y.toFinset := by
  unfold bump at z
  split at z
  next p q a b =>
    exact fun d => d _ (List.mem_toFinset.mpr (List.mem_of_getElem? a)) _
      (List.mem_toFinset.mpr (List.mem_of_getElem? b)) (of_decide_eq_true z)
  contradiction

inductive Mark where
  | block (i j : ℕ)
  | save (n : ℕ)

def without (X Y : List Pt) : List Pt := X.filter fun p => decide (p ∉ Y)

theorem without_set (X Y : List Pt) :
    (without X Y).toFinset=X.toFinset \ Y.toFinset := by
  ext
  simp [without]

def turned (s : Seat) (B : List Pt) := B.map s.pose.map
def addon (L : Link) (B : List Pt) := turned L.side B ++ without L.room basePair

def checkTail (W : Stock) (L : Link) (B : List Pt) : Mark → Bool
  | .block i j => bump (without (turned L.side B) [L.side.1]) (0::L.room) i j
  | .save n => decide (W[n]?=some (addon L B))

def TailList (S W : Stock) : Prop :=
  ∀ L ∈ bridges, ∀ B ∈ S,
    Apart ((turned L.side B).toFinset \ {L.side.1}) (0::L.room).toFinset →
      addon L B ∈ W

theorem tails_of_review {S W : Stock} {K : List (List Mark)}
    (v : review (fun L => review (checkTail W L) S) bridges K=true) : TailList S W := by
  intro L m B n h
  obtain ⟨T,r⟩ := reviewed v m
  obtain ⟨b,x⟩ := reviewed r n
  cases b with
  | block i j =>
    apply (bumped (i:=i) (j:=j) (X:=without (turned L.side B) [L.side.1]) (Y:=0::L.room) x _).elim
    rw [without_set,List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
    exact h
  | save k => exact List.mem_of_getElem? (show W[k]?=some (addon L B) from of_decide_eq_true x)

end Hex.Honey.Grow