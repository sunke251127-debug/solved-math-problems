import GableOrder

/-! One packet carries the base and a single ordered pair of sockets. The separation test only refers to these three small pieces of data. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Gable
open Shores Books
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m k : ℕ} {Z W : Stock}

variable {P : Finset Pt → Prop}

structure Detailed (P : Finset Pt → Prop) (n m : ℕ) (D : List Pt) (Z W : Stock) (w : Part) : Prop where
  holds : ∀ E ∈ w.stock, P E.toFinset
  marks : ∀ E ∈ w.stock, ∃ X Y, Located n m E.toFinset D w.seats.1 w.seats.2 X Y
  distinct : w.stock.Pairwise Distinct
  covers : JoinsAt w.stock D w.seats.1 w.seats.2 Z W
  stats : Measured w.stock w.score

theorem Lined.listed (a : Lined P n m D s t L M)
    (l : Accepts D s Z L) (r : Accepts D t W M) (c : Charted false L M d 0) :
    Detailed P n m D Z W ⟨(s,t),layouts false D L M,tally d 0 identity⟩ := by
  refine ⟨?_,?_,a.separated,?_,a.measure c⟩
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact (a.draw x u y v f).1
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact ⟨_,_,(a.draw x u y v f).2⟩
  · intro X i u Y j p q
    obtain ⟨x,h,f⟩ := l _ i u
    obtain ⟨y,z,m⟩ := r _ j p
    apply c.within (fun h => (Bool.false_ne_true h).elim)
    exact ⟨x,h,y,z,by rw [f,m];exact q,by rw [f,m];exact Congruent.refl _⟩

abbrev Packet := List Pt × Part

def Stamp (n m : ℕ) (p q : Packet) :=
  0<p.1.toFinset.card ∧ ∀ i : I, ∀ b : Bool,
    let g := Reef.switchPose p.1.toFinset q.1.toFinset i b
    same (p.1.map g.map) q.1=true →
      ¬ SamePost g p.2.seats.1 p.2.seats.2 q.2.seats.1 q.2.seats.2 ∧
      (n=m → ¬ SamePost g p.2.seats.1 p.2.seats.2 q.2.seats.2 q.2.seats.1)

instance {p q : Packet} : Decidable (Stamp n m p q) := by
  unfold Stamp
  dsimp only
  infer_instance

abbrev Certified (P : Finset Pt → Prop) (n m : ℕ) (Z W : Stock) (p : Packet) :=
  Detailed P n m p.1 Z W p.2

def Distinguish (n m : ℕ) (p q : Packet) :=
  mark2 p.1≠mark2 q.1 ∨ Stamp n m p q

instance {p q : Packet} : Decidable (Distinguish n m p q) := by
  unfold Distinguish
  infer_instance

theorem cross {p q : Packet} (a : Certified P n m Z W p)
    (b : Certified P n m Z W q) (h : Distinguish n m p q) :
    ∀ E ∈ p.2.stock, ∀ J ∈ q.2.stock, Distinct E J := by
  intro E i J j w
  obtain ⟨g,f⟩ := Congruent.pose_iff.mp w
  obtain ⟨_,_,u⟩ := a.marks _ i
  obtain ⟨_,_,v⟩ := b.marks _ j
  obtain ⟨e,t⟩ := preserved u v f
  rcases h with h|h
  · have c : Congruent p.1.toFinset q.1.toFinset := Congruent.pose_iff.mpr ⟨_,e⟩
    exact h c.invariant
  have o := h.2 g.turn g.mirror
  dsimp only at o
  rw [Reef.fixedBetween h.1 e] at o
  obtain ⟨z,l⟩ := o (same_iff.mpr (by rw [map_list];exact e.symm))
  exact t.elim (fun a => z a.1) (fun b => l b.1 b.2.1)

def contents (V : List Packet) : Stock := V.flatMap fun p => p.2.stock

theorem listed {V : List Packet} (w : ∀ p ∈ V, Certified P n m Z W p)
    (t : V.Pairwise (Distinguish n m)) (u : ∀ A, P A → Within (contents V) A) :
    Result P (contents V) (total (V.map fun p => p.2.score)) := by
  refine ⟨⟨?_,?_,u⟩,?_⟩
  · intro E h
    obtain ⟨p,i,b⟩ := List.mem_flatMap.mp h
    exact (w p i).holds E b
  · refine List.pairwise_flatMap.mpr ⟨fun p i => (w p i).distinct,?_⟩
    refine List.Pairwise.imp_of_mem ?_ t
    intro p q i j f
    exact cross (w p i) (w q j) f
  exact total_stats _ _ _ (fun p i => (w p i).stats)

theorem happens {V : List Packet} {p : Packet} (w : Certified P n m Z W p)
    (v : p ∈ V) :
    JoinsAt (contents V) p.1 p.2.seats.1 p.2.seats.2 Z W :=
  w.covers.mono fun _ i => List.mem_flatMap.mpr ⟨p,v,i⟩

end Grow.Saddle.Gauge.Gable
end Hex.Honey
