import PortRows
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Open generating functions, including the exact gluing operation. -/
namespace Hex.Honey.Charge
open Finset Frontier Mode
variable {α β R : Type} [CommSemiring R]

def subtotal (S : Finset α) (r : α → EndRow) (a : Mode) (z : R) :=
  ∑ x ∈ S, if (r x).side=a then z^(r x).work else 0

def channel (T : Finset β) (w : β → BlockRow) (i o : Mode) (z : R) :=
  ∑ y ∈ T, if i.value=(w y).input.value ∧ (w y).out=o then z^((w y).charge i) else 0

def grand (S : Finset α) (r : α → EndRow) (z : R) :=
  ∑ x ∈ S, z^(r x).total

theorem close_out (S : Finset α) (r : α → EndRow) (z : R) :
    grand S r z=subtotal S r blocked z+z*(subtotal S r free z+subtotal S r high z) := by
  unfold grand subtotal
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases e : (r x).side <;> simp [EndRow.total,e,fee,pow_succ,mul_comm]

theorem feed (S : Finset α) (T : Finset β) (r : α → EndRow) (w : β → BlockRow)
    (o : Mode) (z : R) :
    subtotal (pairs S T r w) (pairedRows r w) o z =
      subtotal S r blocked z * channel T w blocked o z +
      subtotal S r free z * channel T w free o z +
      subtotal S r high z * channel T w high o z := by
  unfold subtotal pairs
  rw [sum_filter,sum_product, sum_mul, sum_mul, sum_mul, ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold channel
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  cases e : (r x).side <;>
    simp only [pairedRows,EndRow.attach,e,pow_add] <;>
    split_ifs <;> simp_all

def assess (z : R) : Poly → R
  | [] => 0
  | a::t => a + z * assess z t

theorem assess_add (z : R) (p q : Poly) :
    assess z (Poly.add p q)=assess z p + assess z q := by
  induction p generalizing q with
  | nil => simp [assess,Poly.add]
  | cons a p ih =>
    cases q with
    | nil => simp [assess,Poly.add]
    | cons b q => simp [assess,Poly.add,ih]; ring

theorem assess_delay (z : R) (k : ℕ) :
    assess z (Poly.delay [1] k)=z^k := by
  induction k with
  | zero => simp [assess,Poly.delay]
  | succ k ih => simp [assess,Poly.delay,ih,pow_succ']

def collect (p : α → Prop) [DecidablePred p] (f : α → ℕ) : List α → Poly
  | [] => []
  | a::t =>
    if p a then Poly.add (Poly.delay [1] (f a)) (collect p f t) else collect p f t

theorem of_table [DecidableEq α] (z : R) (p : α → Prop) [DecidablePred p] (f : α → ℕ)
    {L : List α} (d : L.Nodup) :
    (∑ a ∈ L.toFinset, if p a then z^(f a) else 0)=assess z (collect p f L) := by
  induction L with
  | nil => simp [assess,collect]
  | cons a t ih =>
    obtain ⟨a0,d0⟩ := List.nodup_cons.mp d
    rw [List.toFinset_cons,sum_insert (by simpa using a0),ih d0,collect]
    split <;> simp [assess_add,assess_delay]

def startBins (r : Tag → EndRow) (o : Mode) :=
  collect (fun x => (r x).side=o) (fun x => (r x).work)

def stepBins (w : Tag → BlockRow) (i o : Mode) :=
  collect (fun y => i.value=(w y).input.value ∧ (w y).out=o) (fun y => (w y).charge i)

variable {m : ℕ} {D : Matrix m} {L : List Tag}

theorem Accurate.read_start (a : Accurate D L) (r : Tag → EndRow) (o : Mode) (z : R) :
    subtotal L.toFinset r o z=assess z (startBins r o L) :=
  of_table z _ _ (List.Nodup.of_map _ a.diff)

theorem Accurate.read_step (a : Accurate D L) (w : Tag → BlockRow) (i o : Mode) (z : R) :
    channel L.toFinset w i o z=assess z (stepBins w i o L) :=
  of_table z _ _ (List.Nodup.of_map _ a.diff)

end Hex.Honey.Charge
