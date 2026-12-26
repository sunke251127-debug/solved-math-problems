import Variation

/-! Separate a forced variable into a source at 1 / sink at 0 and
the remaining possibilities. If the latter occurs in an assignment with
only one nonconstant region, the variable occurs only there. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i : D.Area} {b : D.Block} {f g : D.Block → Bool} {c : Bool}

theorem pin_as (e : f b=c) :
    b ∈ pins D.le f ↔ ∀ y, f y=c → D.view c y b → y=b := by
  rw [mem_pins,essential,firstOn,firstOn]
  cases c <;> simp [e,view]

def Extra (f : D.Block → Bool) (b : D.Block) :=
  b ∈ pins D.le f ∧ b ∉ D.starts (f b)

theorem active_pin (a : b ∈ D.starts (f b)) : b ∈ pins D.le f :=
  (D.pin_as (f:=f) rfl).mpr fun y _ => mem_minima.mp a y

theorem fixed_area (h : D.Variation f g i) (a : D.Extra g b)
    (j : D.Area) (m : b ∈ D.sites j) : j=i := by
  by_contra ne
  have w : b ∈ D.middles j ∨ b ∈ D.ports (!(g b)) j :=
    (D.site_split (g b) m).elim Or.inl (fun u =>
      Or.inr (u.resolve_left (fun t => a.2 (D.atPort.mp t).2)))
  obtain ⟨s,t,r⟩ := D.local_source _ w
  have e := (D.pin_as (f:=g) rfl).mp a.1 s (h.2 j ne _ (D.atPort.mp t).1 _ m) r
  exact a.2 (e ▸ (D.atPort.mp t).2)

theorem extra_transfer (h : D.Variation f g i) (a : D.Extra g b)
    (m : b ∈ D.sites i) : D.Extra f b := by
  have eq := h.1 _ m
  refine ⟨(D.pin_as eq.symm).mpr ?_,eq ▸ a.2⟩
  intro y hy e
  have near : D.enclosedPort (g b) i b := by
    refine ⟨m,?_⟩
    rintro _ ⟨p,q,ne,l,r⟩
    exact ne ((D.fixed_area h a _ (D.atPort.mp l).1).trans
      (D.fixed_area h a _ (D.atPort.mp r).1).symm)
  exact (D.pin_as (f:=g) rfl).mp a.1 y ((h.1 y (D.stays_near near e)).trans hy) e

noncomputable def extraCost (f : D.Block → Bool) : ℤ :=
  ((univ.filter (D.Extra f)).card : ℤ)

theorem extra_total [Nonempty D.Area] (G : D.Area → D.Block → Bool)
    (v : ∀ i, D.Variation f (G i) i) : ∑ i, D.extraCost (G i) ≤ D.extraCost f := by
  have one (b : D.Block) :
      (univ.filter (fun i => D.Extra (G i) b)).card ≤ if D.Extra f b then 1 else 0 := by
    obtain ⟨i,u⟩ := D.inside_some b
    split
    · have sub : univ.filter (fun j => D.Extra (G j) b) ⊆ {i} := by
        intro j x
        exact mem_singleton.mpr (D.fixed_area (v j) (mem_filter.mp x).2 i u).symm
      exact (card_le_card sub).trans (card_singleton i).le
    next n =>
      have z : univ.filter (fun j => D.Extra (G j) b)=∅ := by
        apply eq_empty_of_forall_notMem
        intro j x
        have t := (mem_filter.mp x).2
        have l := D.fixed_area (v j) t i u
        exact n (D.extra_transfer (v j) t (l ▸ u))
      rw [z,card_empty]
  unfold extraCost
  rw [← Nat.cast_sum,Int.ofNat_le,double univ univ (fun i => D.Extra (G i)),count_sum univ (D.Extra f)]
  exact sum_le_sum fun b _ => one b

noncomputable def activeCost (f : D.Block → Bool) : ℤ :=
  ((univ.filter fun b => b ∈ D.starts (f b)).card : ℤ)

theorem pin_parts (f : D.Block → Bool) :
    ((pins D.le f).card : ℤ) = D.activeCost f + D.extraCost f := by
  let A := univ.filter fun b => b ∈ D.starts (f b)
  let B := univ.filter (D.Extra f)
  have eq : pins D.le f = A ∪ B := by
    ext b
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and,Extra]
    exact ⟨fun m => or_iff_not_imp_left.mpr (fun n => ⟨m,n⟩),
      fun m => m.elim (D.active_pin) And.left⟩
  have d : Disjoint A B := by
    rw [disjoint_left]
    exact fun _ m n => (mem_filter.mp n).2.2 (mem_filter.mp m).2
  rw [eq,card_union_of_disjoint d,Nat.cast_add]
  rfl
end Hex.Honey.World
