import CheckSym

/-! The five requested symmetry tests are evaluated by one rule for the diagonal. A half turn and each colour of mirror are recorded separately. -/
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


inductive Test where
  | half | keep | swap | mirror | nontrivial
deriving DecidableEq

structure Tally where
  n : ℕ
  half : ℕ
  keep : ℕ
  swap : ℕ
deriving DecidableEq

def Test.flag : Test → Pose → Bool
  | .half, g => !g.mirror && decide (g.turn=3)
  | .keep, g => g.mirror && tint g.turn
  | .swap, g => g.mirror && !tint g.turn
  | .mirror, g => g.mirror
  | .nontrivial, g => g.mirror || decide (g.turn=3)

def Test.holds (f : Test) (A : Finset Pt) :=
  ∃ g : Pose, f.flag g=true ∧ A=A.image g.map

theorem Test.off (f : Test) (g : Pose) (e : g.map=id) : f.flag g=false := by
  have z : g.center=0 := by rw [← g.home_point,g.action,e];rfl
  have p := congrFun e (1,0)
  have q := congrFun e (0,1)
  obtain ⟨c,i,m⟩ := g
  change c=0 at z
  subst c
  have eq : ∀ i : I, ∀ m : Bool, (Pose.mk 0 i m).map (1,0)=(1,0) →
      (Pose.mk 0 i m).map (0,1)=(0,1) → i=0 ∧ m=false := by decide +kernel
  obtain ⟨rfl,rfl⟩ := eq i m p q
  cases f <;> decide

def Test.amount : Test → Tally → ℕ
  | .half, c => c.half
  | .keep, c => c.keep
  | .swap, c => c.swap
  | .mirror, c => c.keep+c.swap
  | .nontrivial, c => c.half+c.keep+c.swap

def tally (n d : ℕ) (g : Pose) : Tally :=
  ⟨n,if Test.half.flag g then d else 0,if Test.keep.flag g then d else 0,
    if Test.swap.flag g then d else 0⟩

theorem Test.of_tally (f : Test) (h : Pose) (l d : ℕ) :
    f.amount (tally l d h)=if f.flag h then d else 0 := by
  cases f <;> cases p : h.mirror <;> cases q : tint h.turn <;>
    simp [tally,Test.amount,Test.flag,p,q]

def Tally.plus (a b : Tally) : Tally :=
  ⟨a.n+b.n,a.half+b.half,a.keep+b.keep,a.swap+b.swap⟩

theorem Test.plus (f : Test) (v w : Tally) :
    f.amount (v.plus w)=f.amount v+f.amount w := by
  cases f <;> simp [Tally.plus,Test.amount] <;> omega

noncomputable def chosen (f : Test) (E : List Pt) : Bool := decide (f.holds E.toFinset)

structure Measured (Z : Stock) (c : Tally) : Prop where
  length : Z.length=c.n
  count : ∀ f : Test, (Z.filter (chosen f)).length=f.amount c

theorem Measured.add {Y : Stock} {v w : Tally} (p : Measured Z v) (q : Measured Y w) :
    Measured (Z++Y) (v.plus w) := by
  refine ⟨by rw [List.length_append,p.length,q.length];rfl,?_⟩
  intro f
  rw [List.filter_append,List.length_append,p.count,q.count,f.plus]

end Saddle
end Grow
end Hex.Honey
