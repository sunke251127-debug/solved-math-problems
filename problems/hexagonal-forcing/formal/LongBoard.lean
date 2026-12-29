import BoardCaps
import LongFork

/-! The same collision test works for the longer branches. Carry the
state-dependent pin cost through the boards. -/
namespace Hex.Honey.Grow
open Finset
variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}

structure DeepBoard (H : List Pt) (s : Seat) (b n : ℕ) (L : List Panel) : Prop where
  basic : ∀ x ∈ L, x.facts H s n
  fit : ∀ x ∈ L, BranchCredit (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b

theorem DeepBoard.far (z : DeepBoard H s b n L) (g : x ∈ L) :
    Apart (H.toFinset \ (Seat.cap s).toFinset) x.cells.toFinset := by
  rw [← without_set]
  exact apart_check (z.basic _ g).2.2.2

theorem DeepBoard.free (z : DeepBoard H s b n L) (g : x ∈ L) : Disjoint H.toFinset x.cells.toFinset :=
  disjoint_patch (z.fit _ g).clear (z.far g)

theorem DeepBoard.len (z : DeepBoard H s b n L) (g : x ∈ L) : x.cells.toFinset.card=n :=
  (List.toFinset_card_of_nodup (z.basic _ g).2.1).trans (z.basic _ g).2.2.1

def DeepPins (s : Seat) (b : ℕ) (L : List Panel) :=
  ∀ x ∈ L, BranchCredit (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b

theorem DeepPins.add {j u v : ℕ} (q : BranchCredit basePair.toFinset X.toFinset true b)
    (a : DeepPins s b L) : DeepPins s b (⟨turned s X,j,u,v⟩::L) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact q.turn s
  exact a _ e

theorem DeepPins.nil (s : Seat) (b : ℕ) : DeepPins s b [] := by simp [DeepPins]

def DeepMass (s : Seat) (b : ℕ) (L : List Panel) :=
  ∀ x ∈ L, LongCap (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b

theorem DeepMass.add {i u v : ℕ} (q : LongCap basePair.toFinset X.toFinset true b)
    (a : DeepMass s b L) : DeepMass s b (⟨turned s X,i,u,v⟩::L) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact q.turn s
  exact a _ e

theorem DeepMass.nil (s : Seat) (b : ℕ) : DeepMass s b [] := by simp [DeepMass]

theorem DeepBoard.append (p : DeepBoard H s b n L) (q : DeepBoard H s b n R) :
    DeepBoard H s b n (L++R) :=
  ⟨fun x m => (List.mem_append.mp m).elim (p.basic x) (q.basic x),
   fun x m => (List.mem_append.mp m).elim (p.fit x) (q.fit x)⟩

theorem DeepMass.append (p : DeepMass s b L) (q : DeepMass s b R) :
    DeepMass s b (L++R) :=
  fun x m => (List.mem_append.mp m).elim (p x) (q x)

theorem sound_long (w : Bool)
    (g : Credit H.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (tint s.2) (tint t.2) a)
    (l : DeepBoard H s b n L) (r : DeepBoard H t c m R) (d : H.Nodup)
    (p : 1≤a+b+c) (e : H.length+n+m=Hex.Honey.H (a+b+c)) :
    SoundStock (a+b+c) (layouts w H L R) := by
  intro B u
  obtain ⟨x,i,y,j,_,v,rfl⟩ := in_layout.mp u
  have ab := apart_of_clear (l.basic _ i).1 (r.basic _ j).1 v
  constructor
  · rw [List.toFinset_append,List.toFinset_append]
    exact g.fork (l.fit _ i) (r.fit _ j) (l.far i) (r.far j) ab p (by
      rw [List.toFinset_card_of_nodup d,l.len i,r.len j,e])
  apply join_fresh (join_fresh d (l.basic _ i).2.1 (l.free i)) (r.basic _ j).2.1
  rw [List.toFinset_append]
  exact disjoint_union_left.mpr ⟨r.free j,ab.disj⟩

theorem volume_long (w : Bool)
    (g : Credit H.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (tint s.2) (tint t.2) a)
    (l : DeepBoard H s b n L) (r : DeepBoard H t c m R)
    (e : BaseCap H.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (tint s.2) (tint t.2) a)
    (p : DeepMass s b L) (q : DeepMass t c R) :
    Less (5452*2^(a+b+c)) (layouts w H L R) := by
  intro B u
  obtain ⟨x,i,y,j,_,v,rfl⟩ := in_layout.mp u
  have ab := apart_of_clear (l.basic _ i).1 (r.basic _ j).1 v
  rw [List.toFinset_append,List.toFinset_append]
  exact e.bound g (l.fit _ i) (r.fit _ j) (l.far i) (r.far j) ab (p _ i) (q _ j)

end Hex.Honey.Grow
