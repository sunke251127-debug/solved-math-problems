import OuterNodes

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ}

theorem joint_sum :
    (∑ i,(D.joint i).card) = ∑ t, if 2 ≤ D.numRegion t then D.numRegion t else 0 := by
  have x (i) : D.joint i=univ.filter (fun t => i ∈ D.adjacentAreas t ∧ 2 ≤ D.numRegion t) := by
    ext t
    simp [D.at_joint,D.at_area]
  simp_rw [x,count_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← count_sum]
  have e : univ.filter (fun i => i ∈ D.adjacentAreas t ∧ 2 ≤ D.numRegion t)=
      if 2 ≤ D.numRegion t then D.adjacentAreas t else ∅ := by
    ext i
    split <;> simp [*]
  rw [e]
  split <;> simp [D.area_card]

theorem num_sum :
    (∑ t, D.numRegion t)+1=Fintype.card D.Gate+Fintype.card D.Area := by
  have e : ∑ t, D.numRegion t=∑ i, (D.figures i).q := D.all_links
  rw [e]
  exact D.total_ends

theorem centre_charge (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) :
    D.centres ≤ ∑ t, D.innerEnd t ∧
    2*D.centres+1 ≤ Fintype.card D.Area ∧
    (∑ i,(D.joint i).card)+D.centres+2 ≤ 2*Fintype.card D.Area := by
  letI := D.area_non hk l
  have a : D.centres ≤ (∑ i,D.innerArea i)+(∑ t,D.innerEnd t) := D.enclosed_count
  rw [sum_eq_zero (fun i _ => (D.outer_region hk l z i).1),zero_add] at a
  have g (t : D.Gate) : D.innerEnd t=0 ∨ (D.innerEnd t=1 ∧ D.numRegion t=3) := by
    by_cases u : D.innerEnd t=0
    · exact .inl u
    obtain ⟨p,h⟩ := card_pos.mp (show 0 < (Honey.enclosed D.A (D.room t.val)).card from
      Nat.pos_of_ne_zero u)
    exact .inr (D.outer_wheel hk l z t (in_enclosed.mp h).1 (in_enclosed.mp h).2).2
  have v (t : D.Gate) : 2*D.innerEnd t+1 ≤ D.numRegion t := by
    have := D.area_pos t
    have := g t
    omega
  have w (t : D.Gate) :
      (if 2 ≤ D.numRegion t then D.numRegion t else 0)+D.innerEnd t+2 ≤ 2*D.numRegion t := by
    have := D.area_pos t
    have := g t
    split <;> omega
  have r := sum_le_sum (s:=univ) (fun t _ => v t)
  have b := sum_le_sum (s:=univ) (fun t _ => w t)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,← mul_sum] at r b
  rw [D.joint_sum]
  have := D.num_sum
  omega

theorem degree_sum [Nonempty D.Area] (s : D.Separated) (l : Lower (OrderStates D.le) k)
    (h : 4 < Fintype.card D.Gate) (x : (D.starts true).card=k) (y : (D.starts false).card=k)
    (c : 1 < Fintype.card D.Area) :
    Fintype.card D.Area+D.hubs.card ≤ ∑ i, (D.joint i).card := by
  have f (i) : 1+(if i ∈ D.hubs then 1 else 0) ≤ (D.joint i).card := by
    split
    next m => exact D.hub_degree s l h x y m
    next => exact card_pos.mpr (D.joint_exists c i)
  have v := sum_le_sum (s:=univ) (fun i _ => f i)
  have e : (univ.filter (fun i => i ∈ D.hubs))=D.hubs := by ext i; simp
  rwa [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,← count_sum,e] at v

theorem side_totals (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) :
    Fintype.card D.Gate=2*k ∧ (D.starts true).card=k ∧ (D.starts false).card=k := by
  have a : 2 ≤ k := by omega
  have b := D.outer_stability hk l
  change 70*k+31*(Fintype.card D.Gate-2*k)+8*D.centres ≤ _ at b
  rw [formula] at z
  have := ceil_formula hk
  have r : Fintype.card D.Gate=(D.starts true).card+(D.starts false).card :=
    D.gate_card (D.separated a l) true
  have x : k ≤ (D.starts true).card := D.law.first_bound l
  have y : k ≤ (D.starts false).card := D.law.dual.first_bound (lower_dual l)
  omega

theorem branch_bounds (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (n : 0 < D.centres) :
    2*D.centres+1 ≤ Fintype.card D.Area ∧
    D.centres+2+D.hubs.card ≤ Fintype.card D.Area := by
  have a : 2 ≤ k := by omega
  letI := D.area_non a l
  obtain ⟨m,x,y⟩ := D.side_totals hk l z
  obtain ⟨_,b,t⟩ := D.centre_charge a l z
  have := D.degree_sum (D.separated a l) l (by omega) x y (by omega)
  omega

end Hex.Honey.World
