import QuarticCubic
import DirectMotion
import Booklet

/-! There is a single nominated symmetry for a placement table.
When a moment vanishes, a positive answer still needs an explicit
isometry. No implication from vanishing to symmetry is assumed. -/
namespace Hex.Honey
open Finset

theorem ParityMotion.zero_of_flip {A : Finset Pt} (h : ParityMotion true A A) :
    Quartic.hand (Quartic.moment A)=0 := by
  obtain ⟨g,t,z⟩ := h
  exact Quartic.obstructs_flip z.symm t

end Hex.Honey

namespace Hex.Honey.Quartic
open Finset Grow
set_option autoImplicit false
set_option maxHeartbeats 1000000

def Turning (A : Finset Pt) :=
  ∃ g : Pose, g.mirror=false ∧ g.turn≠0 ∧ A.image g.map=A

def HalfTurn (A : Finset Pt) :=
  ∃ g : Pose, g.mirror=false ∧ g.turn=3 ∧ A.image g.map=A

structure Signs (A : Finset Pt) : Prop where
  nonzero : moment A≠0
  mirror : hand (moment A)=0 ↔ ParityMotion true A A
  half : moment3 A=0 ↔ HalfTurn A
  exclusive : ¬(hand (moment A)=0 ∧ moment3 A=0)

theorem Signs.only_half {A : Finset Pt} (h : Signs A) : Turning A ↔ HalfTurn A := by
  constructor
  · rintro ⟨g,e,n,x⟩
    exact ⟨g,e,(obstructs_turn x e h.nonzero).resolve_left n,x⟩
  rintro ⟨g,e,f,x⟩
  exact ⟨g,e,by rw [f];decide,x⟩

def axis (r : Raw) : Bool := decide (hand (value r)=0)
def half (r : Raw) : Bool := decide (value3 r=0)

def checked (g : Pose) (X : List Pt) (r : Raw) : Bool :=
  decide (value r≠0) &&
    (!axis r || (g.mirror && aligned X X g)) &&
    (!half r || (!g.mirror && decide (g.turn=3) && aligned X X g))

theorem checked_ok {X : List Pt} {g : Pose} (n : X.Nodup)
    (q : checked g X (read X)=true) : Signs X.toFinset := by
  simp only [checked,axis,half,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,exact_moment n,exact_cubic n] at q
  obtain ⟨⟨a,b⟩,c⟩ := q
  have f (l : aligned X X g=true) : X.toFinset.image g.map=X.toFinset := by
    rw [← map_list]
    exact same_iff.mp l
  refine ⟨a,⟨fun z => ?_,ParityMotion.zero_of_flip⟩,⟨fun z => ?_,?_⟩,?_⟩
  · obtain ⟨m,v⟩ := b.resolve_left (not_not.mpr z)
    exact ⟨g,m,(f v).symm⟩
  · obtain ⟨⟨m,t⟩,v⟩ := c.resolve_left (not_not.mpr z)
    exact ⟨g,m,t,f v⟩
  · rintro ⟨u,m,t,v⟩
    exact obstructs_half v m t
  rintro ⟨z,w⟩
  have h := (b.resolve_left (not_not.mpr z)).1
  have j := (c.resolve_left (not_not.mpr w)).1.1
  exact Bool.false_ne_true (j.symm.trans h)

structure Trace where
  key : ℤ
  flip : Bool
  spin : Bool
  ok : Bool

def trace (g : Pose) (X : List Pt) (r : Raw) : Trace :=
  ⟨label r,axis r,half r,checked g X r⟩

def table (g : Pose) (w : Bool) (H : List Pt) (L R : List Grow.Panel) : List Trace :=
  L.flatMap fun x =>
    (R.filter fun y => (!w || decide (x.ix≤y.ix)) && clearPair x y).map
      fun y => trace g (H++x.cells++y.cells) (merge (merge (read H) (read x.cells)) (read y.cells))

theorem table_exact (g : Pose) (w : Bool) (H : List Pt) (L R : List Grow.Panel) :
    table g w H L R=(layouts w H L R).map (fun X => trace g X (read X)) := by
  simp only [layouts,table,List.map_flatMap,List.map_map,Function.comp_def,read_append]

def inspect (T : List Trace) (a : List ℤ) (f h : ℕ) :=
  T.all Trace.ok && decide (T.map Trace.key=a) &&
    decide ((T.filter Trace.flip).length=f) && decide ((T.filter Trace.spin).length=h)

def mirrorMark (X : List Pt) := axis (read X)
def turnMark (X : List Pt) := half (read X)

structure Measured (S : Stock) (a : List ℤ) (f h : ℕ) : Prop where
  test : ∀ X ∈ S, X.Nodup → Signs X.toFinset
  key : S.map (fun X => label (read X))=a
  mirrors : (S.filter mirrorMark).length=f
  halves : (S.filter turnMark).length=h

variable {S T : Stock} {a b : List ℤ} {f h m n : ℕ}

theorem Measured.add (p : Measured S a f h) (q : Measured T b m n) :
    Measured (S++T) (a++b) (f+m) (h+n) := by
  refine ⟨fun X x => (List.mem_append.mp x).elim (p.test X) (q.test X),?_,?_,?_⟩
  · rw [List.map_append,p.key,q.key]
  · rw [List.filter_append,List.length_append,p.mirrors,q.mirrors]
  rw [List.filter_append,List.length_append,p.halves,q.halves]

theorem Measured.make {w : Bool} {H : List Pt} {L R : List Grow.Panel} (g : Pose)
    (c : inspect (table g w H L R) a f h=true) :
    Measured (layouts w H L R) a f h := by
  rw [table_exact] at c
  simp only [inspect,Bool.and_eq_true,List.all_eq_true,List.mem_map,decide_eq_true_eq,
    List.map_map,List.filter_map,List.length_map,Function.comp_def] at c
  obtain ⟨⟨⟨p,q⟩,y⟩,z⟩ := c
  refine ⟨fun X x e => checked_ok (g:=g) e ?_,q,y,z⟩
  exact p (trace g X (read X)) ⟨X,x,rfl⟩

end Hex.Honey.Quartic
