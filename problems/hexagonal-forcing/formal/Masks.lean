import FaceEdges
namespace Hex.Honey
open Finset
abbrev Mask := I → Bool
def bit (c : Bool) : ℕ := if c then 1 else 0
def six (m : Mask) := bit (m 0)+bit (m 1)+bit (m 2)+bit (m 3)+bit (m 4)+bit (m 5)
def ringBits (A : Finset Pt) (p : Pt) (i : I) := decide (p+dir i ∈ A)
def visits (S : Finset V) (p : Pt) (i : I) := decide (corner p i ∈ S)
def tint (i : I) := (tip i).1

theorem sum_mask (m : Mask) : ∑ i : I, bit (m i) = six m := by
  rw [show (univ : Finset I)={0,1,2,3,4,5} by decide +kernel]
  simp [six,add_assoc]

theorem six_le {m n : Mask} (h : ∀ i, m i=true → n i=true) :
    six m ≤ six n := by
  rw [← sum_mask,← sum_mask]
  refine sum_le_sum fun i _ => ?_
  have := h i
  unfold bit
  split_ifs <;> first | decide | contradiction | tauto

theorem six_filter (P : I → Prop) [DecidablePred P] :
    (univ.filter P).card=six (fun i => decide (P i)) := by
  rw [count_sum,← sum_mask]
  simp [bit]

theorem degree_six (A : Finset Pt) (p : Pt) : degreeA A p=six (ringBits A p) :=
  six_filter _
theorem visits_six (S : Finset V) (p : Pt) : (corners p ∩ S).card=six (visits S p) := by
  have k : corners p ∩ S = (univ.filter (fun i => corner p i ∈ S)).image (corner p) := by
    ext v
    simp only [mem_inter,mem_corners,mem_image,mem_filter,mem_univ,true_and]
    grind
  rw [k,card_image_of_injective _ (corner_inj p),six_filter]
  rfl

@[simp] theorem true_bits (A : Finset Pt) (p : Pt) (i : I) :
    ringBits A p i=true ↔ p+dir i ∈ A := decide_eq_true_iff
@[simp] theorem true_visits (S : Finset V) (p : Pt) (i : I) :
    visits S p i=true ↔ corner p i ∈ S := decide_eq_true_iff
@[simp] theorem corner_tint (p : Pt) (i : I) : (corner p i).1=tint i := rfl
theorem diff_tint (i : I) : tint (i+1)= !tint i :=
  (show ∀ j : I, tint (j+1)= !tint j by decide +kernel) _
theorem prev_tint (i : I) : tint (i-1)= !tint i :=
  (show ∀ j : I, tint (j-1)= !tint j by decide +kernel) _

def mask6 (a b c d e f : Bool) : Mask :=
  fun i => match i.val with
   | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

theorem cases6 {P : Mask → Prop} (h : ∀ a b c d e f, P (mask6 a b c d e f)) (m : Mask) : P m := by
  have eq : m=mask6 (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) := by
    funext i
    have c : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide +kernel
    rcases c i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  exact h ..

def freeAt (m : Mask) (i : I) := !(m i || m (i+1))
def spikeAt (m : Mask) (c : Bool) (i : I) :=
  (tint i == c) && freeAt m (i-1) && freeAt m i && freeAt m (i+1)
def fullAt (m : Mask) (c : Bool) (i : I) := (tint i == c) && m i && m (i+1)

set_option maxHeartbeats 5000000 in
theorem local_inequality (m : Mask) (c : Bool) :
    2+six (fullAt m (!c)) ≤ six m+six (spikeAt m c) := by
  revert c
  refine cases6 (P:=fun n => ∀ c, 2+six (fullAt n (!c)) ≤ six n+six (spikeAt n c)) ?_ m
  decide +kernel
end Hex.Honey
