import Deficit

/-! Counting shared terminals, including their equality conditions. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

noncomputable def forks (r : ℕ) := univ.filter (fun t => D.numRegion t=r)

theorem at_fork (r : ℕ) : t ∈ D.forks r ↔ D.numRegion t=r := by simp [forks]

theorem fork_count (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) :
    (D.forks 2).card+2*(D.forks 3).card+1=Fintype.card D.Area ∧
    (∑ i,(D.joint i).card)=2*(D.forks 2).card+3*(D.forks 3).card ∧
    D.centres ≤ (D.forks 3).card := by
  have two : 2 ≤ k := by omega
  letI := D.area_non two l
  let f := fun r t => if D.numRegion t=r then 1 else (0:ℕ)
  have id (r) : (∑ t, f r t)=(D.forks r).card := by simp [f,forks]
  have b (t : D.Gate) :
      f 2 t+2*f 3 t+1=D.numRegion t ∧
      (if 2 ≤ D.numRegion t then D.numRegion t else 0)=2*f 2 t+3*f 3 t := by
    have := D.area_pos t
    have := (D.arity hk l z t).1
    have h : D.numRegion t=1 ∨ D.numRegion t=2 ∨ D.numRegion t=3 := by omega
    rcases h with h|h|h <;> simp [f,h]
  have a := sum_congr (s₁:=(univ : Finset D.Gate)) rfl fun t _ => (b t).1
  have c := sum_congr (s₁:=(univ : Finset D.Gate)) rfl fun t _ => (b t).2
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    card_univ,id] at a c
  have : univ.sum D.numRegion + 1 = Fintype.card D.Gate + Fintype.card D.Area := D.num_sum
  refine ⟨by omega,D.joint_sum.trans c,?_⟩
  rw [← id]
  apply (D.centre_charge two l z).1.trans
  apply sum_le_sum
  intro t _
  by_cases h : D.innerEnd t=0
  · omega
  obtain ⟨p,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨a,b⟩ := in_enclosed.mp m
  obtain ⟨_,e,g⟩ := D.outer_wheel two l z t a b
  simp [e,f,g]

theorem fork_leaves (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (c : 1 < Fintype.card D.Area) :
    D.hubs.card+2+(D.forks 3).card ≤ Fintype.card D.Area ∧
    (D.hubs.card+2+(D.forks 3).card=Fintype.card D.Area →
      ∀ i, (D.joint i).card=1+(if i ∈ D.hubs then 1 else 0)) := by
  have a : 2 ≤ k := by omega
  letI := D.area_non a l
  obtain ⟨h,x,y⟩ := D.side_totals hk l z
  obtain ⟨p,q,_⟩ := D.fork_count hk l z
  have u (i) (_ : i ∈ (univ : Finset D.Area)) :
      1+(if i ∈ D.hubs then 1 else 0) ≤ (D.joint i).card := by
    split
    next m => exact D.hub_degree (D.separated a l) l (by omega) x y m
    next => exact card_pos.mpr (D.joint_exists c i)
  have e : (∑ i : D.Area, (1+(if i ∈ D.hubs then 1 else 0))) =
      Fintype.card D.Area+D.hubs.card := by
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  have := sum_le_sum u
  refine ⟨by omega,fun b i => ?_⟩
  by_contra r
  have := sum_lt_sum u ⟨i,mem_univ _,lt_of_le_of_ne (u i (mem_univ _)) (Ne.symm r)⟩
  omega

theorem extremal_forks (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (n : 0 < D.centres)
    (c : Fintype.card D.Area=2*D.centres+1) (f : D.hubs.card+1=D.centres) :
    (D.forks 2).card=0 ∧ (D.forks 3).card=D.centres ∧
    (∀ i, (D.joint i).card=1+(if i ∈ D.hubs then 1 else 0)) ∧
    (∀ i, ∀ t ∈ D.joint i, D.numRegion t=3) := by
  obtain ⟨u,_,w⟩ := D.fork_count hk l z
  have v := (D.fork_leaves hk l z (by omega)).2 (by omega)
  refine ⟨by omega,by omega,v,fun i t a => ?_⟩
  have := (D.arity hk l z t).1
  have := (D.at_joint.mp a).2
  by_contra e
  have : 0 < (D.forks 2).card := card_pos.mpr ⟨t,(D.at_fork _).mpr (by omega)⟩
  omega

end Hex.Honey.World
