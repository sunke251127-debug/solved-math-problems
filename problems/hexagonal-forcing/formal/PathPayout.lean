import RateRule
import BillStep
import PathTail

/-! Transfer along a joint minimizer. The recurrence needs neither
a choice of geometry nor a preferred orientation. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b x : D.Block} {S T : Finset D.Area}

def throughPath : ℕ → Bool → Rate → ℕ
  | 0,h,F => ((endData h).map fun a => F a.1 a.2.2).sum
  | d+1,h,F => throughPath d (!h) (foldBill (middleData h) F)

theorem tail_value (a : D.Alternates) (v : D.HasRates) (q : ∀ i, D.DistinctHues i)
    (l : D.LinkedOn S) (m : i ∈ S) (p : t ∈ D.joint i)
    (w : t ∉ D.ties S i) (d : ℕ) (c : S.card=d+1) (F : Rate) :
    D.payout S t F=throughPath d (D.isHub i) F := by
  induction d generalizing i t S F with
  | zero =>
    have e : {i}=S := eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by rw [card_singleton,c])
    have b := v i t p t p
    rw [if_pos rfl] at b
    rw [← e,throughPath]
    exact b (fun a => F a.1 a.2.2)
  | succ d ih =>
    obtain ⟨u,j,b,n,h,z,y,eq⟩ := D.step_path a (by omega) l m (q i) p w
    have r := v i t p u (D.in_ties.mp (b.symm ▸ mem_singleton_self u)).1
    rw [if_neg n] at r
    have g : D.isHub j=(!D.isHub i) :=
      by by_cases z : j ∈ D.hubs <;> simp [isHub,eq,z]
    rw [throughPath,D.payout_step m b p F (Or.inl n) r,
        ih (D.keep_linked l b) h z y (by rw [card_erase_of_mem m];omega),g]

def pathFrequency (n k : ℕ) := throughPath (2*n-1) true
  (foldBill (endData false) fun _ m => if m=k then 1 else 0)

set_option maxHeartbeats 1800000 in
theorem path_frequency {n : ℕ} (p : 0<n) (a : JointOptimal D.A (4*n+3)) (k : ℕ) :
    frequency D.A k=pathFrequency n k := by
  have d := (D.joint_regular p a.1).mp a
  have v := D.rates p a.1 d
  obtain ⟨_,h,f⟩ := D.regular p a.1
  haveI : Nonempty D.Area := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r⟩ := ‹Nonempty D.Area›
  have s := D.start_tree (by omega)
  obtain ⟨i,m,y,_,t,l⟩ := d.1.pick_leaf s (by rw [card_univ];omega) r
  obtain ⟨j,z,x,b,g⟩ := D.last_path d.1 l
  have w : t ∈ D.joint i := (D.in_ties.mp (l.symm ▸ mem_singleton_self t)).1
  have u := v i t w t w
  have yi : D.isHub i=false := decide_eq_false y
  have zj : D.isHub j=true := decide_eq_true (by tauto)
  rw [if_pos rfl,yi] at u
  let F : Rate := fun _ n => if n=k then 1 else 0
  have eq : frequency D.A k=D.payout univ t F := D.exact_frequency k
  unfold pathFrequency
  rw [eq,D.payout_step m l w F (Or.inr (fun _ _ _ => rfl)) u,
    D.tail_value d.1 v (fun i => (d.2.2.1 i).1) (D.keep_linked s.linked l) z x b (2*n-1)
      (by rw [card_erase_of_mem m,card_univ];omega),zj]

end Hex.Honey.World
