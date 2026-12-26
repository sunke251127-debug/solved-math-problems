import Charges
/-! Compute a signed local score and show that the whole family of
inequalities on local assignments is equivalent to the forcing threshold. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

noncomputable def extras (i : D.Area) (f : D.Block → Bool) :=
  (D.sites i).filter (fun b => D.Alone i b ∧ D.Extra f b)

noncomputable def score (i : D.Area) (f : D.Block → Bool) : ℤ :=
  ((D.extras i f).card:ℤ) +
    (∑ b ∈ D.ports true i, bitZ (f b)*D.weight true i b) +
      ∑ b ∈ D.ports false i, (1-bitZ (f b))*D.weight false i b

theorem extras_eq (v : D.Variation f g i) :
    D.extraCost g=((D.extras i f).card:ℤ) := by
  have e : univ.filter (D.Extra g)=D.extras i f := by
    ext b
    simp only [mem_filter,mem_univ,true_and,extras,D.extra_retract v]
  rw [extraCost,e]

theorem flux_by_ports (a : D.Separated) (i : D.Area) (f : D.Block → Bool) :
    (∑ b, bitZ (f b)*D.flux i b) =
      (∑ b ∈ D.ports true i, bitZ (f b)*D.weight true i b) -
        ∑ b ∈ D.ports false i, bitZ (f b)*D.weight false i b := by
  have e : ∑ b ∈ D.ports true i ∪ D.ports false i, bitZ (f b)*D.flux i b =
      ∑ b, bitZ (f b)*D.flux i b := by
    refine sum_subset (subset_univ _) ?_
    intro x _ n
    rw [D.flux_support, mul_zero]
    by_contra! z
    rw [← D.both true,mem_union] at z
    exact n (mem_union.mpr (z.2.imp (fun l => D.atPort.mpr ⟨z.1,l⟩)
      (fun l => D.atPort.mpr ⟨z.1,l⟩)))
  rw [← e,sum_union (a.mono (D.port_sub true i) (D.port_sub false i))]
  simp [weight,mul_neg,sum_neg_distrib]

theorem weighted_pins (a : D.Separated) (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) (v : D.Variation f g i) :
    ((pins D.le g).card:ℤ)=(k:ℤ)+D.score i f-D.target i := by
  rw [D.pin_parts,D.extras_eq v,D.active_local v,t,D.flux_by_ports a,score,target,
    D.side_balance a s t]
  simp only [sub_mul,one_mul,sum_sub_distrib]
  omega

def OnSites (i : D.Area) (f : D.Block → Bool) :=
  ∀ b ∈ D.sites i, ∀ y ∈ D.sites i, D.le b y → f b=true → f y=true

theorem stay_order (v : D.Variation f g i) (m : D.OnSites i f) :
    OrderStates D.le g := by
  intro a b r ga
  refine D.by_steps (fun z => g z=true) ?_ r ga
  intro e h y
  change g (D.origin true e)=true at y
  change g (D.origin (!true) e)=true
  by_cases u : D.origin true e=D.origin (!true) e
  · rwa [← u]
  obtain ⟨j,l,d⟩ := D.cross_zone true h u
  by_cases n : j=i
  · subst j
    rw [v.1 _ d]
    exact m _ l _ d (D.order_edge h) ((v.1 _ l).symm.trans y)
  · exact (v.2 _ n _ d _ l).trans y

theorem weighted_test (a : D.Separated) (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) :
    forcing D.A=k ↔
      ∀ i f, D.OnSites i f → D.target i ≤ D.score i f := by
  constructor
  · intro eq i f h
    obtain ⟨g,v⟩ := D.variation f i
    have := D.pin_count g (D.stay_order v h)
    have := D.weighted_pins a s t v
    omega
  · intro h
    apply (D.direct_test s t).mpr
    rintro f l ⟨i,u⟩
    have m : D.OnSites i f := fun b _ y _ => l b y
    have := h i f m
    have := D.weighted_pins a s t (f:=f) (g:=f) (i:=i) ⟨fun _ _ => rfl,u⟩
    omega

end Hex.Honey.World
