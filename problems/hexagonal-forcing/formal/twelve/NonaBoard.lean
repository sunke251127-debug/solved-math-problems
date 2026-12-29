import NonaAnchor
import Booklet
import BoardCaps

/-! A pair of arbitrary screened branch lists around one central end. -/
namespace Hex.Honey.Grow
open Finset
variable {H X Y Z : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}

structure PivotBoard (H : List Pt) (s : Seat) (b n : ℕ) (L : List Panel) : Prop where
  basic : ∀ x ∈ L, x.facts H s n
  fit : ∀ x ∈ L, LockedArm (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b

theorem PivotBoard.far (z : PivotBoard H s b n L) (g : x ∈ L) :
    Apart (H.toFinset \ (Seat.cap s).toFinset) x.cells.toFinset := by
  rw [← without_set]
  exact apart_check (z.basic _ g).2.2.2

theorem PivotBoard.free (z : PivotBoard H s b n L) (g : x ∈ L) : Disjoint H.toFinset x.cells.toFinset :=
  disjoint_patch (z.fit _ g).clear (z.far g)

theorem PivotBoard.len (z : PivotBoard H s b n L) (g : x ∈ L) : x.cells.toFinset.card=n :=
  (List.toFinset_card_of_nodup (z.basic _ g).2.1).trans (z.basic _ g).2.2.1

def PivotPins (s : Seat) (b : ℕ) (L : List Panel) :=
  ∀ x ∈ L, LockedArm (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b

theorem PivotPins.add {j u v : ℕ} (q : LockedArm basePair.toFinset X.toFinset true b)
    (a : PivotPins s b L) : PivotPins s b (⟨turned s X,j,u,v⟩::L) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact q.turn s
  exact a _ e

theorem PivotPins.nil (s : Seat) (b : ℕ) : PivotPins s b [] := by simp [PivotPins]

theorem PivotBoard.append (p : PivotBoard H s b n L) (q : PivotBoard H s b n R) :
    PivotBoard H s b n (L++R) :=
  ⟨fun x m => (List.mem_append.mp m).elim (p.basic x) (q.basic x),
   fun x m => (List.mem_append.mp m).elim (p.fit x) (q.fit x)⟩

structure CrownPin (H Z : List Pt) (s t : Seat) : Prop where
  center : SupportedPivot H.toFinset Z.toFinset true 1
  west : (Seat.cap s).toFinset ⊆ Z.toFinset
  east : (Seat.cap t).toFinset ⊆ Z.toFinset
  sw : tint s.2=true
  se : tint t.2=true
  size : Z.toFinset.card=6

def TripleStock (k : ℕ) (S : Stock) : Prop :=
  ∀ B ∈ S, (Optimal B.toFinset k ∧ HasTriple B.toFinset) ∧ B.Nodup

theorem TripleStock.sound {S : Stock} (u : TripleStock k S) : SoundStock k S :=
  fun B m => ⟨(u B m).1.1,(u B m).2⟩

theorem sound_pivot (w : Bool) (g : CrownPin H Z s t)
    (l : PivotBoard H s b n L) (r : PivotBoard H t c m R) (d : H.Nodup)
    (p : 3≤c+(b+1)) (e : H.length+n+m=Hex.Honey.H (c+(b+1))) :
    TripleStock (c+(b+1)) (layouts w H L R) := by
  intro B u
  obtain ⟨x,i,y,j,_,v,rfl⟩ := in_layout.mp u
  have ab := apart_of_clear (l.basic _ i).1 (r.basic _ j).1 v
  constructor
  · rw [List.toFinset_append,List.toFinset_append]
    have m₁ := l.fit _ i
    have m₂ := r.fit _ j
    rw [g.sw] at m₁
    rw [g.se] at m₂
    exact g.center.join_two m₁ m₂ g.west g.east (l.far i) (r.far j) ab p (by
      rw [List.toFinset_card_of_nodup d,l.len i,r.len j,e]) g.size
  apply join_fresh (join_fresh d (l.basic _ i).2.1 (l.free i)) (r.basic _ j).2.1
  rw [List.toFinset_append]
  exact disjoint_union_left.mpr ⟨r.free j,ab.disj⟩

variable {S T : Stock} {u v : List ℤ} {g z : Buck 6}

structure PivotBook (S : Stock) (k : ℕ) (u : List ℤ) (g : Buck 6) (n : ℕ) : Prop where
  chart : Tagged S u k
  triple : TripleStock k S
  route : Buck.split 22 6 u=g
  size : u.length=n

theorem Booklet.pivot (p : Booklet w H L R u g n) (h : TripleStock k (layouts w H L R)) :
    PivotBook (layouts w H L R) k u g n := ⟨p.chart.make h.sound,h,p.route,p.size⟩

theorem PivotBook.add (p : PivotBook S k u g m) (q : PivotBook T k v z n) :
    PivotBook (S++T) k (u++v) (Buck.join 6 g z) (m+n) :=
  ⟨p.chart.add q.chart, fun x t => (List.mem_append.mp t).elim (p.triple x) (q.triple x),
    Buck.add p.route q.route,by rw [List.length_append,p.size,q.size]⟩

end Hex.Honey.Grow
