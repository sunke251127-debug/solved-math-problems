import ReversedEnd
import Mathlib.Data.Fintype.EquivFin

/-! Counting classes when their cardinalities are one or two.
The only loss is half of the number of inputs with a distinct mate. -/
namespace Hex.Honey.Charge.Atlas
open Series Finset Signal
open scoped Classical

variable {r n : ℕ} {W V U : Signal r} (D : Atlas r)
noncomputable def fiber (n : ℕ) (W : Signal r) :=
  (pool r n).filter fun V => Congruent (D.draw W) (D.draw V)
noncomputable def classes (n : ℕ) := (pool r n).image (D.fiber n)
noncomputable def paired (n : ℕ) :=
  (pool r n).filter fun W => ∃ V ∈ D.fiber n W, V ≠ W

theorem in_fiber : V ∈ D.fiber n W ↔ V.len=n ∧ Congruent (D.draw W) (D.draw V) := by
  rw [fiber,mem_filter,in_pool]

theorem own (u : W.len=n) : W ∈ D.fiber n W :=
  (D.in_fiber).mpr ⟨u,Congruent.refl _⟩

theorem common (e : Congruent (D.draw W) (D.draw V)) : D.fiber n W=D.fiber n V := by
  ext p
  rw [in_fiber,in_fiber]
  exact and_congr_right fun _ => ⟨fun m => e.symm.trans m,fun m => e.trans m⟩

theorem mates (h : 0<n) (u : W.len=n) (v : V ∈ D.fiber n W) (t : U ∈ D.fiber n W)
    (nv : V ≠ W) (nt : U ≠ W) : V=U := by
  obtain ⟨l,e⟩ := D.in_fiber.mp v
  obtain ⟨k,f⟩ := D.in_fiber.mp t
  have a := D.broad (W:=W) (by omega)
  rcases (a.sign (D.broad (W:=V) (by omega)) e).2 with g|g
  · exact (nv (D.decode (by omega) (by omega) g).symm).elim
  rcases (a.sign (D.broad (W:=U) (by omega)) f).2 with z|z
  · exact (nt (D.decode (by omega) (by omega) z).symm).elim
  exact D.decode (by omega) (by omega) (g.pair z)

theorem small (h : 0<n) (u : W.len=n) :
    (D.fiber n W).card=if W ∈ D.paired n then 2 else 1 := by
  have w := D.own u
  have y : W ∈ D.paired n ↔ ∃ V ∈ D.fiber n W, V ≠ W := by
    rw [paired,mem_filter,and_iff_right (in_pool.mpr u)]
  split
  next g =>
    obtain ⟨V,v,t⟩ := y.mp g
    have q : D.fiber n W={V,W} := by
      ext U
      rw [mem_insert,mem_singleton]
      exact ⟨fun m => or_iff_not_imp_right.mpr (D.mates h u m v · t),by
        rintro (rfl|rfl) <;> assumption⟩
    rw [q,card_pair t]
  next g =>
    apply card_eq_one.mpr
    refine ⟨W,?_⟩
    ext U
    rw [mem_singleton]
    exact ⟨fun m => by_contra (fun e => g (y.mpr ⟨_,m,e⟩)),fun e => e.symm ▸ w⟩

theorem identity (h : 0<n) :
    2*(D.classes n).card + (D.paired n).card=2*(pool r n).card := by
  let weight (T : Finset (Signal r)) := if T.card=1 then 2 else 1
  have z : ∑ W ∈ pool r n, weight (D.fiber n W)=2*(D.classes n).card := by
    rw [← sum_fiberwise_of_maps_to (s:=pool r n) (t:=D.classes n) (g:=D.fiber n)
      (fun _ a => mem_image_of_mem _ a)]
    apply Eq.trans _ (show ∑ _ ∈ D.classes n, (2:ℕ)=2*(D.classes n).card by
      simp [mul_comm])
    apply sum_congr rfl
    intro T a
    obtain ⟨V,u,rfl⟩ := mem_image.mp a
    have f : {W ∈ pool r n | D.fiber n W=D.fiber n V}=D.fiber n V := by
      ext W
      rw [mem_filter,in_fiber,in_pool]
      exact ⟨fun x => ⟨x.1,(D.in_fiber.mp (x.2 ▸ D.own x.1 : W ∈ D.fiber n V)).2⟩,
        fun x => ⟨x.1,D.common x.2.symm⟩⟩
    rw [f]
    calc
      _ = ∑ _ ∈ D.fiber n V, weight (D.fiber n V) := sum_congr rfl (fun W y =>
        congrArg weight (D.common (D.in_fiber.mp y).2.symm))
      _ = 2 := by
        simp only [sum_const,smul_eq_mul,weight,D.small h (in_pool.mp u)]
        split <;> decide
  rw [← z]
  have t : (D.paired n).card=∑ W ∈ pool r n, if W ∈ D.paired n then 1 else 0 := by
    have y : (pool r n).filter (· ∈ D.paired n)=D.paired n :=
      filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr (filter_subset ..))
    rw [← sum_filter,y,sum_const,smul_eq_mul,mul_one]
  rw [t,← sum_add_distrib]
  apply Eq.trans _ (show ∑ _ ∈ pool r n, (2:ℕ)=2*(pool r n).card by simp [mul_comm])
  apply sum_congr rfl
  intro W p
  unfold weight
  rw [D.small h (in_pool.mp p)]
  split <;> decide

end Hex.Honey.Charge.Atlas
