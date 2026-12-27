import SeamCost
import LabelListing

/-! An outlet has three possibilities for a source. The value can
be low and blocked, low and flippable, or high and flippable.
While the outlet remains open we exclude its price. -/
namespace Hex.Honey.Charge
open Finset

inductive Mode where
  | blocked | free | high
  deriving DecidableEq, Repr

def Mode.value : Mode → Bool
  | .high => true
  | _ => false

def Mode.fee : Mode → ℕ
  | .blocked => 0
  | _ => 1

structure EndRow where
  side : Mode
  work : ℕ
  deriving DecidableEq

structure BlockRow where
  input : Mode
  out : Mode
  work : ℕ
  deriving DecidableEq

def EndRow.total (a : EndRow) := a.work+a.side.fee
def BlockRow.charge (u : BlockRow) (i : Mode) := u.work+min i.fee u.input.fee

def EndRow.attach (a : EndRow) (b : BlockRow) : EndRow :=
  ⟨b.out,a.work+b.charge a.side⟩

structure Record (P : Patch) (o : Pt) {α : Type} (S : Finset α)
    (f : α → State) (r : α → EndRow) : Prop extends Listing P S f where
  last : ∀ x ∈ S, (r x).side.value=f x (B o)
  price : ∀ x ∈ S, Fee P (f x) ∅ (r x).total
  pending : ∀ x ∈ S, Fee P (f x) {B o} (r x).work

structure Transfer (P : Patch) (i o : Pt) {α : Type} (S : Finset α)
    (f : α → State) (r : α → BlockRow) : Prop extends Listing P S f where
  start : ∀ x ∈ S, (r x).input.value=f x (B i)
  last : ∀ x ∈ S, (r x).out.value=f x (B o)
  full : ∀ x ∈ S, Fee P (f x) ∅ ((r x).work+(r x).input.fee+(r x).out.fee)
  left : ∀ x ∈ S, Fee P (f x) {B i} ((r x).work+(r x).out.fee)
  right : ∀ x ∈ S, Fee P (f x) {B o} ((r x).work+(r x).input.fee)
  both : ∀ x ∈ S, Fee P (f x) {B i,B o} (r x).work

variable {P Q : Patch} {α β : Type} {S : Finset α} {T : Finset β}
  {f : α → State} {g : β → State} {i o : Pt}
  {r : α → EndRow} {w : β → BlockRow}

def pairs (S : Finset α) (T : Finset β) (r : α → EndRow) (w : β → BlockRow) :=
  (S ×ˢ T).filter fun a => (r a.1).side.value=(w a.2).input.value

theorem in_pairs {x : α} {y : β} : (x,y) ∈ pairs S T r w ↔
    x ∈ S ∧ y ∈ T ∧ (r x).side.value=(w y).input.value := by
  simp [pairs,and_assoc]

def pairedRows (r : α → EndRow) (w : β → BlockRow) (a : α × β) :=
  (r a.1).attach (w a.2)

theorem Record.join (l : Record P i S f r) (d : Transfer Q i o T g w)
    (p : Perfect P) (q : Perfect Q) (z : Seam P Q i) (e : Q.M o o) :
    Record (paste P Q) o (pairs S T r w) (joined P f g) (pairedRows r w) := by
  have j (x y) : (x,y) ∈ pairs S T r w ↔ x ∈ S ∧ y ∈ T ∧ f x (B i)=g y (B i) := by
    rw [in_pairs]
    exact and_congr_right fun a => and_congr_right fun b => by rw [l.last x a,d.start y b]
  have k := l.toListing.join d.toListing p q z j
  have h := black (q.adjacent _ _ e)
  refine ⟨k,?_,?_,?_⟩
  all_goals
    rintro ⟨x,y⟩ m
    obtain ⟨a,b,t⟩ := (j x y).mp m
    have rq : Same Q (joined P f g (x,y)) (g y) := splice_right z (l.legal x a) (d.legal y b) t
  · exact (d.last y b).trans (rq _ h).symm
  all_goals
    have lp : Same P (joined P f g (x,y)) (f x) := splice_left _ _ _
    have lp0 := (l.price x a).congr (by simp [Active]) lp
    have lp1 := (l.pending x a).congr (by simpa [Active] using black (p.adjacent _ _ z.mp)) lp
    have a1 := black (q.adjacent _ _ z.mq)
  · have r0 := (d.full y b).congr (by simp [Active]) rq
    have r1 := (d.left y b).congr (by simpa [Active] using a1) rq
    have v := seam_cost p q z (by simp [Active]) (k.legal _ m) lp0 lp1 r0 r1
    have u : (pairedRows r w (x,y)).total =
        min ((r x).total+((w y).work+(w y).out.fee))
          ((r x).work+((w y).work+(w y).input.fee+(w y).out.fee)) := by
      simp only [pairedRows,EndRow.total,EndRow.attach,BlockRow.charge]
      omega
    rw [u]
    exact v
  have r0 := (d.right y b).congr (by simpa [Active] using h) rq
  have r1 := (d.both y b).congr (by simp [Active,a1,h]) rq
  have v := seam_cost p q z (by simpa [Active] using h) (k.legal _ m) lp0 lp1 r0 r1
  have u : (pairedRows r w (x,y)).work =
      min ((r x).total+(w y).work) ((r x).work+((w y).work+(w y).input.fee)) := by
    simp only [pairedRows,EndRow.total,EndRow.attach,BlockRow.charge]
    omega
  rw [u]
  exact v

theorem Record.at_origin (l : Record P i S f r) :
    Record (relocate (-i) P) 0 S (slide (-i) f) r := by
  refine ⟨l.toListing.move _,?_,?_,?_⟩
  · intro x m
    rw [l.last x m]
    simp [slide,move,B]
  · intro x m
    simpa [slide] using (l.price x m).slide (-i)
  intro x m
  have z : move (-i) (B i)=B 0 := by simp [move,B]
  simpa only [slide,image_singleton,z] using (l.pending x m).slide (-i)

end Hex.Honey.Charge
