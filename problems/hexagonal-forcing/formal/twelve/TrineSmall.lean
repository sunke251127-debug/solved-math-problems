import TrineTypes

/-! Incidences of ternary terminals in minimum-area systems. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem low_forks (a : Optimal D.A k) (u : 1≤k) (v : k≤2) :
    D.forks 3=∅ ∧ D.losses=∅ := by
  have s := a.2.2.2
  rw [formula] at s
  unfold sizeFormula at s
  have h := D.coarser.1
  have z := D.total_ends
  by_cases b : k=1
  · have q : (∑ i, (D.figures i).q)=0 := by split_ifs at s <;> omega
    have c (t) : D.numRegion t=0 := by
      have e := single_le_sum (s:=univ) (f:=fun t => (D.costs t).r)
        (fun _ _ => Nat.zero_le _) (mem_univ t)
      rw [D.all_links,q] at e
      exact Nat.eq_zero_of_le_zero e
    constructor
    · apply eq_empty_of_forall_notMem
      intro t m
      have := (D.at_fork 3).mp m
      have := c t
      omega
    apply eq_empty_of_forall_notMem
    rintro ⟨i,t⟩ m
    have p := card_pos.mpr ⟨_,(D.loss_iff.mp m).1⟩
    rw [D.area_card,c] at p
    omega
  have m : k=2 := by omega
  subst k
  have l : Lower (OrderStates D.le) 2 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have w := D.separated (by decide) l
  have q := sum_le_sum (s:=univ) (fun i _ => D.two_hues w i)
  rw [sum_const,card_univ,smul_eq_mul] at q
  have d : D.A.card=13 := by simpa using s
  constructor
  · apply eq_empty_of_forall_notMem
    intro t e
    have := (D.at_fork 3).mp e
    have n : (D.adjacentAreas t).card ≤ Fintype.card D.Area := card_le_univ _
    rw [D.area_card] at n
    omega
  have x : 2 ≤ (D.starts true).card := D.law.first_bound l
  have y : 2 ≤ (D.starts false).card := D.law.dual.first_bound (lower_dual l)
  have f : Fintype.card D.Gate=(D.starts true).card+(D.starts false).card := D.gate_card w true
  have := D.coarser.2
  have count (c : Bool) : (D.starts c).card=2 := by cases c <;> omega
  apply eq_empty_of_forall_notMem
  rintro ⟨i,t⟩ e
  obtain ⟨j,r⟩ := D.loss_iff.mp e
  have hit := D.hue_port w j
  let c := D.hue t.val
  let num (s : Bool) : ℤ := ∑ b ∈ D.starts s, if D.route i b=t.val then (1:ℤ) else 0
  have formula : D.valence i t=num c-num (!c) := by
    unfold valence weight num c flux
    cases D.hue t.val <;> simp
  have high : 1≤num c := by
    have k := D.atPort.mp hit
    have g := single_le_sum (s:=D.starts c)
      (f:=fun b => if D.route i b=t.val then (1:ℤ) else 0)
      (fun _ _ => by dsimp only; split <;> omega) k.2
    dsimp only at g
    rw [if_pos (D.route_self k.1)] at g
    exact g
  have low : num (!c)≤1 := by
    obtain ⟨u,p,g⟩ := D.port_each (!c) i
    have ne : D.route i u.val≠t.val := by
      rw [D.route_self ((D.near i u).mpr p)]
      intro e
      have h' : t.val ∈ D.starts (!c) := by rw [e] at g;exact g
      exact D.not_both w (D.atPort.mp hit).2 h'
    unfold num
    rw [← add_sum_erase _ _ g,if_neg ne,zero_add]
    have b := sum_le_sum (s:=(D.starts (!c)).erase u.val)
      (f:=fun b => if D.route i b=t.val then (1:ℤ) else 0) (g:=fun _ => (1:ℤ))
      (fun _ _ => by dsimp only; split <;> omega)
    dsimp only at b
    rw [sum_const,card_erase_of_mem g,count] at b
    exact b
  omega

end Hex.Honey.World
