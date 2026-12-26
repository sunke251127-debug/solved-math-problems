import Branches

/-! Signed contributions of the components left by removing one
region. The route function identifies a side of this cut. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

noncomputable def flux (i : D.Area) (b : D.Block) : ℤ :=
  (∑ x ∈ D.starts true, if D.route i x=b then (1:ℤ) else 0) -
   ∑ x ∈ D.starts false, if D.route i x=b then (1:ℤ) else 0

noncomputable def weight (c : Bool) (i : D.Area) (b : D.Block) : ℤ :=
  if c then D.flux i b else -D.flux i b

theorem flux_support (i) (n : b ∉ D.sites i ∨ b ∉ D.tops) : D.flux i b=0 := by
  have e (c) (x) (m : x ∈ D.starts c) : D.route i x ≠ b := by
    rintro rfl
    exact n.elim (fun a => a (D.route_site i x))
      (fun a => a (D.route_top i (D.inTops.mpr (D.in_gate m))))
  have h (c) : (∑ x ∈ D.starts c, if D.route i x=b then (1:ℤ) else 0)=0 :=
    sum_eq_zero fun x m => if_neg (e c x m)
  rw [flux,h,h,sub_zero]

theorem flux_expand (f : D.Block → Bool) (i : D.Area) :
    (∑ b, bitZ (f b)*D.flux i b) =
      (∑ x ∈ D.starts true, bitZ (f (D.route i x))) -
       ∑ x ∈ D.starts false, bitZ (f (D.route i x)) := by
  simp only [flux,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm,sum_comm (s:=univ) (t:=D.starts false)]
  simp [mul_ite]

theorem flux_const (i : D.Area) :
    (∑ b, D.flux i b)=((D.starts true).card:ℤ)-(D.starts false).card := by
  simpa [bitZ] using D.flux_expand (fun _ => true) i

theorem active_local (v : D.Variation f g i) :
    D.activeCost g=(D.starts false).card+(∑ b, bitZ (f b)*D.flux i b) := by
  rw [D.active_eval,D.flux_expand]
  simp_rw [D.via_site v]
  omega

theorem flux_total (s : (D.starts true).card=k) (t : (D.starts false).card=k)
    (b : D.Block) :
    (∑ i, D.flux i b)=(if b ∈ D.starts true then 1 else 0) -
      (if b ∈ D.starts false then 1 else 0) := by
  let f := fun y => decide (y=b)
  have z := D.active_total s t _ (fun i => D.retract i f)
  have g (i) : D.activeCost (fun x => f (D.route i x))=(k:ℤ)+D.flux i b := by
    rw [D.active_local (D.retract i f),t]
    simp [f,bitZ,ite_mul]
  have u (c) : (∑ x ∈ D.starts c, bitZ (f x))=if b ∈ D.starts c then 1 else 0 := by
    simp [bitZ,f]
  simp only [g, sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at z
  rw [D.active_eval, u, u, t] at z
  omega

theorem private_weight (s : D.Separated) (m : b ∈ D.ports c i) (a : D.Alone i b) :
    D.weight c i b=1 := by
  have e (x) : D.route i x=b ↔ x=b :=
    ⟨D.route_alone a,by rintro rfl;exact D.route_self (D.atPort.mp m).1⟩
  have h := (D.atPort.mp m).2
  have n := D.not_both s h
  cases c <;> simp [weight,flux,e,h] at n ⊢ <;> simp [n]

theorem weight_sum (a : D.Separated) (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) (m : b ∈ D.starts c) :
    (∑ i, D.weight c i b)=1 := by
  have n := D.not_both a m
  cases c
  · change b ∉ D.starts true at n
    change (∑ i, -D.flux i b)=1
    rw [sum_neg_distrib,D.flux_total s t,if_neg n,if_pos m]
    decide
  · change b ∉ D.starts false at n
    change (∑ i, D.flux i b)=1
    rw [D.flux_total s t,if_pos m,if_neg n]
    decide

theorem side_balance (a : D.Separated) (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) (i) :
    (∑ b ∈ D.ports true i, D.weight true i b)=
      ∑ b ∈ D.ports false i, D.weight false i b := by
  have m : ∑ b ∈ D.ports true i ∪ D.ports false i, D.flux i b=0 := by
    have h : ∑ b, D.flux i b=0 := by rw [D.flux_const,s,t,sub_self]
    refine (sum_subset (subset_univ _) ?_).trans h
    intro x _ n
    apply D.flux_support
    by_contra! z
    rw [← D.both true,mem_union] at z
    exact n (mem_union.mpr (z.2.imp (fun l => D.atPort.mpr ⟨z.1,l⟩)
      (fun l => D.atPort.mpr ⟨z.1,l⟩)))
  rw [sum_union (a.mono (D.port_sub true i) (D.port_sub false i))] at m
  simp only [weight, if_true, Bool.false_eq_true, if_false, sum_neg_distrib]
  omega

noncomputable def target (i : D.Area) := ∑ b ∈ D.ports true i, D.weight true i b

theorem target_sum (a : D.Separated) (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) : (∑ i, D.target i)=k := by
  have e (i) : D.target i=∑ b ∈ D.starts true, D.weight true i b := by
    refine sum_subset (D.port_sub true i) ?_
    intro b m n
    exact D.flux_support i (.inl (fun y => n (D.atPort.mpr ⟨y,m⟩)))
  simp_rw [e]
  rw [sum_comm]
  have h := sum_congr (s₁:=D.starts true) rfl (fun b m => D.weight_sum a s t m)
  rw [h,sum_const,nsmul_eq_mul,mul_one,s]

end Hex.Honey.World
