import ExtraPins

/-! Every graph with the same number k of sources and sinks has forcing
number k iff each admissible one-region variation costs at least k.
This is independent of the sharp size theorem. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {f : D.Block → Bool}

theorem active_eval (f : D.Block → Bool) :
    D.activeCost f = (∑ b ∈ D.starts true, bitZ (f b)) +
      ((D.starts false).card:ℤ) - ∑ b ∈ D.starts false, bitZ (f b) := by
  have h : ∀ b : D.Block,
      (if b ∈ D.starts (f b) then (1:ℤ) else 0) =
      (if b ∈ D.starts true then bitZ (f b) else 0) +
      (if b ∈ D.starts false then 1-bitZ (f b) else 0) := by
    intro b
    cases f b <;> simp [bitZ]
  unfold activeCost
  rw [count_sum,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,h,sum_add_distrib]
  rw [← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter,filter_mem_eq_inter,univ_inter,
    sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,add_sub_assoc]

theorem active_total (s : (D.starts true).card=k) (t : (D.starts false).card=k)
    (G : D.Area → D.Block → Bool) (v : ∀ i, D.Variation f (G i) i) :
    ∑ i, D.activeCost (G i) + k = D.activeCost f + (Fintype.card D.Area:ℤ)*k := by
  obtain ⟨d,e⟩ := D.constant_shift G v
  have sum_over (S : Finset D.Block) :
      (∑ i, ∑ b ∈ S, bitZ (G i b)) = (∑ b ∈ S, bitZ (f b)) + (S.card:ℤ)*d := by
    rw [sum_comm]
    simp_rw [e]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  simp only [D.active_eval,sum_sub_distrib,sum_add_distrib,sum_over,sum_const,nsmul_eq_mul,
    card_univ,s,t]
  ring

theorem pin_count (f : D.Block → Bool) (l : OrderStates D.le f) :
    forcing D.A ≤ (pins D.le f).card :=
  D.firm (witness_iff D.A) f l _ ((D.law.pin_iff l _).mpr Subset.rfl)

theorem has_best : ∃ f, OrderStates D.le f ∧ (pins D.le f).card=forcing D.A := by
  obtain ⟨f,h,S,u,v⟩ := (D.pin_transfer _).mp ((witness_iff D.A _).mpr (le_refl _))
  exact ⟨f,h,le_antisymm ((card_le_card ((D.law.pin_iff h _).mp u)).trans v) (D.pin_count f h)⟩

theorem one_area_bound [Nonempty D.Area] (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) (G : D.Area → D.Block → Bool)
    (v : ∀ i, D.Variation f (G i) i) :
    (∑ i, ((pins D.le (G i)).card:ℤ)) + k ≤
      ((pins D.le f).card:ℤ) + (Fintype.card D.Area:ℤ)*k := by
  have a := D.active_total s t G v
  have h := D.extra_total G v
  simp only [D.pin_parts,sum_add_distrib]
  omega

theorem one_area_test [Nonempty D.Area] (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) :
    forcing D.A=k ↔
      ∀ g, OrderStates D.le g → D.OneArea g → k ≤ (pins D.le g).card := by
  constructor
  · intro h g ok _
    exact h.symm.le.trans (D.pin_count g ok)
  · intro cost
    obtain ⟨f,leg,best⟩ := D.has_best
    choose G v using D.variation f
    have u (i : D.Area) : (k:ℤ) ≤ (pins D.le (G i)).card :=
      Int.ofNat_le.mpr (cost _ (D.variation_ok leg (v i)) ⟨i,(v i).2⟩)
    have b := sum_le_sum (s:=(univ : Finset D.Area)) (fun i _ => u i)
    rw [sum_const,card_univ,nsmul_eq_mul] at b
    have a := D.one_area_bound s t G v
    have z : forcing D.A ≤ k :=
      (D.law.first_bound (D.firm (witness_iff D.A))).trans s.le
    omega

/-- The criterion can test the candidates for the extremal shape problem.
It requires no guesses about the number or size of local pieces. -/
theorem shape_test [Nonempty D.Area] (hk : 3 ≤ k) (size : D.A.card=H k) :
    forcing D.A=k ↔
      (D.starts true).card=k ∧ (D.starts false).card=k ∧
      ∀ g, OrderStates D.le g → D.OneArea g → k ≤ (pins D.le g).card := by
  constructor
  · rintro rfl
    obtain ⟨a,b,_⟩ := D.actual_tight hk size
    exact ⟨a,b,(D.one_area_test a b).mp rfl⟩
  · rintro ⟨a,b,z⟩
    exact (D.one_area_test a b).mpr z
end Hex.Honey.World
