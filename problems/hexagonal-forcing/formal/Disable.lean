import WeightedLocal
/-! Testing a local threshold by disabling a single shared terminal. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

noncomputable def disable (c : Bool) (b x : D.Block) := if x=b then !c else c

theorem disable_ok (m : b ∈ D.starts c) :
    OrderStates D.le (D.disable c b) := by
  intro u v h
  cases c
  · have r : u=b → v=b := fun z => mem_minima.mp m _ (show D.view false v b by rwa [← z])
    simp [disable]
    exact r
  · have r : v=b → u=b := fun z => mem_minima.mp m _ (show D.view true u b by rwa [← z])
    simp [disable]
    exact mt r

theorem disable_cost (s : (D.starts true).card=k) (t : (D.starts false).card=k)
    (v : D.Variation (D.disable c b) g i) :
    D.activeCost g=(k:ℤ)-D.weight c i b := by
  rw [D.active_local v,t]
  cases c
  · simp [disable,bitZ,weight,ite_mul]
  · have e (x) : bitZ (D.disable true b x)*D.flux i x=
        D.flux i x-(if x=b then D.flux i b else 0) := by
      by_cases h : x=b <;> simp [disable,bitZ,h]
    simp_rw [e]
    rw [sum_sub_distrib,D.flux_const,s,t]
    simp [weight,sub_eq_add_neg]

theorem upper_weight (l : Lower (OrderStates D.le) k)
    (s : (D.starts true).card=k) (t : (D.starts false).card=k) (i : D.Area)
    (m : b ∈ D.starts c) :
    D.weight c i b ≤ ((D.extras i (D.disable c b)).card:ℤ) := by
  obtain ⟨g,v⟩ := D.variation (D.disable c b) i
  have u := D.variation_ok (D.disable_ok m) v
  have q : (k:ℤ) ≤ (pins D.le g).card :=
    Int.ofNat_le.mpr (l g u _ ((D.law.pin_iff u _).mpr Subset.rfl))
  rw [D.pin_parts,D.extras_eq v,D.disable_cost s t v] at q
  omega

theorem disable_extra (a : ¬D.Alone i b) (u : x ∈ D.extras i (D.disable c b)) :
    x ∈ D.sites i ∧ D.Alone i x ∧ x ≠ b ∧ x ∉ D.starts c ∧
      ∀ y, D.view c y x → y ≠ b → y=x := by
  obtain ⟨h,n,m⟩ := mem_filter.mp u
  have ne : x ≠ b := fun e => a (e ▸ n)
  have e : D.disable c b x=c := if_neg ne
  refine ⟨h,n,ne,by rw [← e];exact m.2,?_⟩
  exact fun y t d => (D.pin_as e).mp m.1 y (if_neg d) t

theorem hub_weight (a : D.Separated) (l : Lower (OrderStates D.le) k)
    (s : (D.starts true).card=k) (t : (D.starts false).card=k)
    (m : b ∈ D.ports c i) (n : ¬D.Alone i b) (h : i ∈ D.hubs) :
    D.weight c i b ≤ 0 := by
  obtain ⟨v,w,r⟩ := exists_mem_ne
    (show 1 < (D.ports c i).card by rw [D.two_ports a c h]; decide) b
  have e : D.extras i (D.disable c b)=∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro x z
    obtain ⟨u,_,_,p,q⟩ := D.disable_extra n z
    have y : x ∈ D.middles i ∨ x ∈ D.ports (!c) i :=
      (D.site_split c u).imp_right fun f => f.resolve_left (fun g => p (D.atPort.mp g).2)
    have d := q v (D.through a c h x y v w) r
    exact p (d ▸ (D.atPort.mp w).2)
  simpa [e] using D.upper_weight l s t i (D.atPort.mp m).2

end Hex.Honey.World
