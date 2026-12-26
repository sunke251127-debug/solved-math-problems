import OuterEstimate
/-! Retraction of the blocks onto a region. A block looks into the
region through the unique site whose value it must copy when the
other regions are all constant. No externally supplied tree. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

def Alone (i : D.Area) (b : D.Block) := ∀ j, b ∈ D.sites j → j=i

def Copies (i : D.Area) (x y : D.Block) :=
  ∀ f : D.Block → Bool, (∀ j, j ≠ i → D.Uniform f j) → f x=f y

theorem copies_site (i : D.Area) (x : D.Block) :
    ∃ y ∈ D.sites i, D.Copies i x y := by
  let P := fun b => ∃ y ∈ D.sites i, D.Copies i b y
  have here (b) (a : b ∈ D.sites i) : P b := ⟨b,a,fun _ _ => rfl⟩
  have step (e) (m : e ∈ D.E) :
      P (D.lab (net.left e)) ↔ P (D.lab (net.right e)) := by
    change P (D.origin true e) ↔ P (D.origin (!true) e)
    by_cases t : D.origin true e=D.origin (!true) e
    · rw [t]
    obtain ⟨j,h,u⟩ := D.cross_zone true m t
    by_cases d : j=i
    · subst j
      exact iff_of_true (here _ h) (here _ u)
    constructor
    · rintro ⟨v,a,b⟩
      exact ⟨v,a,fun f r => (r j d _ u _ h).trans (b f r)⟩
    · rintro ⟨v,a,b⟩
      exact ⟨v,a,fun f r => (r j d _ h _ u).trans (b f r)⟩
  obtain ⟨v,r⟩ := some_vertex (D.area_flat i).non
  have a := D.flat.linked.good.conn (fun w => P (D.lab w))
    step v (D.site_sub i r) (here _ (D.atVertex r)) _ (D.rep_active x)
  simpa only [D.rep_lab] using a

noncomputable def route (i : D.Area) (x : D.Block) := (D.copies_site i x).choose

theorem route_site (i) (x) : D.route i x ∈ D.sites i := (D.copies_site i x).choose_spec.1

theorem via_site (v : D.Variation f g i) (x) : g x=f (D.route i x) :=
  ((D.copies_site i x).choose_spec.2 g v.2).trans (v.1 _ (D.route_site i x))

theorem route_self (m : b ∈ D.sites i) : D.route i b=b := by
  obtain ⟨u,v⟩ := D.variation (fun y => decide (y=b)) i
  have h := (D.via_site v b).symm.trans (v.1 b m)
  simpa using h

theorem retract (i : D.Area) (f : D.Block → Bool) :
    D.Variation f (fun x => f (D.route i x)) i := by
  obtain ⟨g,h⟩ := D.variation f i
  rwa [← show g=(fun x => f (D.route i x)) from funext (D.via_site h)]

theorem route_alone (a : D.Alone i b) (z : D.route i x=b) : x=b := by
  let f := fun y => decide (y=b)
  have h : D.Variation f f i := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro j n u s w t
    have l : u ≠ b := fun d => n (a j (d ▸ s))
    have r : w ≠ b := fun d => n (a j (d ▸ t))
    simp [f,l,r]
  have e := D.via_site h x
  simpa [f,z] using e

theorem route_top (i : D.Area) (m : x ∈ D.tops) : D.route i x ∈ D.tops := by
  by_contra n
  have t := D.atMiddle.mpr ⟨D.route_site i x,n⟩
  have a : D.Alone i (D.route i x) := D.middle_unique t
  exact n (D.route_alone a (x:=x) rfl ▸ m)

theorem extra_retract (v : D.Variation f g i) :
    D.Extra g b ↔ b ∈ D.sites i ∧ D.Alone i b ∧ D.Extra f b := by
  constructor
  · intro a
    letI : Nonempty D.Area := ⟨i⟩
    obtain ⟨j,t⟩ := D.inside_some b
    have h := D.fixed_area v a
    have u : b ∈ D.sites i := h j t ▸ t
    exact ⟨u,h,D.extra_transfer v a u⟩
  · rintro ⟨u,a,h⟩
    have e := v.1 _ u
    refine ⟨(D.pin_as e).mpr ?_,by rw [e];exact h.2⟩
    intro y hy t
    have m : D.enclosedPort (f b) i b := by
      refine ⟨u,?_⟩
      rintro _ ⟨p,q,ne,l,r⟩
      exact ne ((a _ (D.atPort.mp l).1).trans (a _ (D.atPort.mp r).1).symm)
    exact (D.pin_as (f:=f) rfl).mp h.1 y ((v.1 _ (D.stays_near m t)).symm.trans hy) t

end Hex.Honey.World
