import DuoFinish
import NonaCount
import TrineCore

/-! Two unequal types of limb. The long side must also identify a hub. -/
namespace Hex.Honey.Grow
open Finset
variable {H X Y Z : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}

structure PricedBoard (H : List Pt) (s : Seat) (b c n : ℕ) (L : List Panel) : Prop where
  basic : ∀ x ∈ L, x.facts H s n
  fit : ∀ x ∈ L, PricedArm (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b c

theorem PricedBoard.far (z : PricedBoard H s b c n L) (g : x ∈ L) :
    Apart (H.toFinset \ (Seat.cap s).toFinset) x.cells.toFinset := by
  rw [← without_set]
  exact apart_check (z.basic _ g).2.2.2

theorem PricedBoard.free (z : PricedBoard H s b c n L) (g : x ∈ L) : Disjoint H.toFinset x.cells.toFinset :=
  disjoint_patch (z.fit _ g).clear (z.far g)

theorem PricedBoard.len (z : PricedBoard H s b c n L) (g : x ∈ L) : x.cells.toFinset.card=n :=
  (List.toFinset_card_of_nodup (z.basic _ g).2.1).trans (z.basic _ g).2.2.1

def PricedPins (s : Seat) (b c : ℕ) (L : List Panel) :=
  ∀ x ∈ L, PricedArm (Seat.cap s).toFinset x.cells.toFinset (tint s.2) b c

theorem PricedPins.add {j u v : ℕ} (q : PricedArm basePair.toFinset X.toFinset true b c)
    (a : PricedPins s b c L) : PricedPins s b c (⟨turned s X,j,u,v⟩::L) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact q.turn s
  exact a _ e

theorem PricedPins.nil (s : Seat) (b c : ℕ) : PricedPins s b c [] := by simp [PricedPins]

theorem PricedBoard.append (p : PricedBoard H s b c n L) (q : PricedBoard H s b c n R) :
    PricedBoard H s b c n (L++R) :=
  ⟨fun x m => (List.mem_append.mp m).elim (p.basic x) (q.basic x),
   fun x m => (List.mem_append.mp m).elim (p.fit x) (q.fit x)⟩

def SideSignals (s : Seat) (L : List Panel) :=
  ∀ x ∈ L, MarkedExtension (Seat.cap s).toFinset x.cells.toFinset (!tint s.2)

theorem SideSignals.add {j u v : ℕ} (q : MarkedLimb basePair.toFinset X.toFinset false)
    (a : SideSignals s L) : SideSignals s (⟨turned s X,j,u,v⟩::L) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact q.turn s
  exact a _ e

theorem SideSignals.nil (s : Seat) : SideSignals s [] := by simp [SideSignals]

theorem SideSignals.append (p : SideSignals s L) (q : SideSignals s R) :
    SideSignals s (L++R) :=
  fun x m => (List.mem_append.mp m).elim (p x) (q x)

theorem CrownPin.switch (p : CrownPin H Z s t) : CrownPin H Z t s :=
  ⟨p.center,p.east,p.west,p.se,p.sw,p.size⟩

def NegativeStock (S : Stock) := ∀ B ∈ S, NegativeTen B.toFinset ∧ B.Nodup

theorem NegativeStock.sound {S : Stock} (h : NegativeStock S) : SoundStock 10 S :=
  fun B m => ⟨(h B m).1.1,(h B m).2⟩

theorem sound_negative (g : CrownPin H Z s t)
    (l : PricedBoard H s 3 2 20 L) (r : PricedBoard H t 6 7 55 R)
    (z : SideSignals t R) (d : H.Nodup) (e : H.length=9) :
    NegativeStock (layouts false H L R) := by
  intro B u
  obtain ⟨x,i,y,j,_,v,rfl⟩ := in_layout.mp u
  have ab := apart_of_clear (l.basic _ i).1 (r.basic _ j).1 v
  constructor
  · rw [List.toFinset_append,List.toFinset_append]
    have m₁ := l.fit _ i
    have m₂ := r.fit _ j
    have w := z _ j
    rw [g.sw] at m₁
    rw [g.se] at m₂ w
    exact g.center.negative m₁ m₂ w g.west g.east (l.far i) (r.far j) ab (by
      rw [List.toFinset_card_of_nodup d,l.len i,r.len j,e,formula]
      decide) g.size
  apply join_fresh (join_fresh d (l.basic _ i).2.1 (l.free i)) (r.basic _ j).2.1
  rw [List.toFinset_append]
  exact disjoint_union_left.mpr ⟨r.free j,ab.disj⟩

variable {S T : Stock} {u v : List ℤ} {g z : Buck 6}

structure NegativeBook (S : Stock) (u : List ℤ) (g : Buck 6) (n : ℕ) : Prop where
  chart : Tagged S u 10
  exacts : NegativeStock S
  route : Buck.split 22 6 u=g
  size : u.length=n

theorem Booklet.negative (p : Booklet w H L R u g n) (h : NegativeStock (layouts w H L R)) :
    NegativeBook (layouts w H L R) u g n := ⟨p.chart.make h.sound,h,p.route,p.size⟩

theorem NegativeBook.add (p : NegativeBook S u g m) (q : NegativeBook T v z n) :
    NegativeBook (S++T) (u++v) (Buck.join 6 g z) (m+n) :=
  ⟨p.chart.add q.chart,fun x t => (List.mem_append.mp t).elim (p.exacts x) (q.exacts x),
    Buck.add p.route q.route,by rw [List.length_append,p.size,q.size]⟩

theorem NegativeBook.catalogue (h : NegativeBook S u g n) (b : Buck.distinct 6 g)
    (c : ∀ A, NegativeTen A → Within S A) :
    S.length=n ∧ Represents NegativeTen (fun i : Fin S.length => (S.get i).toFinset) :=
  h.chart.classified (Buck.check h.route b) h.size (fun _ v => (h.exacts _ v).1)
    (fun p t => p.keeps_negative_ten trine_tables t) c

end Hex.Honey.Grow
