import Direct

/-! One-region variation principle. Starting with a monotone assignment,
keep one region unchanged and make each other region constant. The choice
of bit can depend on the branch containing the region. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b u : D.Block} {f g : D.Block → Bool}

def Uniform (f : D.Block → Bool) (i : D.Area) : Prop :=
  ∀ b ∈ D.sites i, ∀ u ∈ D.sites i, f b=f u

def Variation (f g : D.Block → Bool) (i : D.Area) : Prop :=
  (∀ b ∈ D.sites i, g b=f b) ∧ ∀ j, j ≠ i → D.Uniform g j

theorem inside_some [Nonempty D.Area] (b : D.Block) : ∃ i, b ∈ D.sites i := by
  rcases D.port_cover true b with h|⟨i,h⟩|⟨i,h⟩
  · obtain ⟨i,m⟩ := D.incident_port h
    exact ⟨i,(D.atPort.mp m).1⟩
  · exact ⟨i,(D.atPort.mp h).1⟩
  · exact ⟨i,(D.atMiddle.mp h).1⟩

theorem variation (f : D.Block → Bool) (i : D.Area) : ∃ g, D.Variation f g i := by
  obtain ⟨T,h⟩ := D.asTree
  obtain ⟨u,v,k⟩ := T.parity fun j b => if j=i then f b else false
  let col := fun b => xor (u i) (v b)
  let row := fun j => xor (u i) (u j)
  let point := fun j b => if j=i then f b else row j
  have eq (j b) (m : b ∈ D.sites j) (t : b ∈ D.tops) : col b=point j b := by
    have a : b ∈ T.touch j := by
      rw [h]
      exact mem_image.mpr ⟨⟨b,t⟩,(D.near j _).mp m,rfl⟩
    have z := k _ _ a
    by_cases d : j=i
    · rw [if_pos d,d] at z
      exact z.trans (if_pos d).symm
    · rw [if_neg d] at z
      have q : v b=u j := (show ∀ x y : Bool, xor x y=false → y=x by decide) _ _ z
      simp [col,point,d,row,q]
  let g := fun b => if n : b ∈ D.tops then col b else point (D.middle_cover n).choose b
  have value (j b) (m : b ∈ D.sites j) : g b=point j b := by
    by_cases t : b ∈ D.tops
    · exact (dif_pos t).trans (eq j b m t)
    · have r := D.middle_unique (D.middle_cover t).choose_spec j m
      simp only [g,dif_neg t,← r]
  refine ⟨g,fun b m => (value i b m).trans (if_pos rfl),?_⟩
  intro j n b mb a ma
  rw [value j b mb,value j a ma]
  simp [point,n]

theorem variation_ok (leg : OrderStates D.le f) (h : D.Variation f g i) : OrderStates D.le g := by
  intro a b r ga
  refine D.by_steps (fun v => g v=true) ?_ r ga
  intro e m y
  change g (D.origin true e)=true at y
  change g (D.origin (!true) e)=true
  by_cases t : D.origin true e=D.origin (!true) e
  · rwa [← t]
  obtain ⟨j,l,u⟩ := D.cross_zone true m t
  by_cases d : j=i
  · subst j
    rw [h.1 _ u]
    exact leg _ _ (D.order_edge m) ((h.1 _ l).symm.trans y)
  · exact (h.2 _ d _ u _ l).trans y

def OneArea (g : D.Block → Bool) := ∃ i, ∀ j, j ≠ i → D.Uniform g j

noncomputable def bitZ (v : Bool) : ℤ := if v then 1 else 0

theorem constant_shift (G : D.Area → D.Block → Bool)
    (v : ∀ i, D.Variation f (G i) i) :
    ∃ d : ℤ, ∀ b, ∑ i, bitZ (G i b) = bitZ (f b)+d := by
  let z (b) := (∑ i, bitZ (G i b)) - bitZ (f b)
  have same (i b) (m : b ∈ D.sites i) :
      z b=∑ j ∈ univ.erase i, bitZ (G j b) := by
    change (∑ j, bitZ (G j b))-bitZ (f b) = _
    rw [← add_sum_erase _ _ (mem_univ i),(v i).1 _ m]
    omega
  have edge (e : Seg) (m : e ∈ D.E) : z (D.lab (net.left e))=z (D.lab (net.right e)) := by
    change z (D.origin true e)=z (D.origin (!true) e)
    by_cases t : D.origin true e=D.origin (!true) e
    · rw [t]
    obtain ⟨i,h,k⟩ := D.cross_zone true m t
    rw [same i _ h,same i _ k]
    exact sum_congr rfl (fun j hj => congrArg bitZ ((v j).2 i (mem_erase.mp hj).1.symm _ h _ k))
  let a := D.anyBlock
  refine ⟨z a,fun b => ?_⟩
  have base := D.flat.linked.good.conn (fun x => z (D.lab x)=z a)
      (fun e m => by simp only [edge e m]) _ (D.rep_active a) (congrArg z (D.rep_lab a)) _ (D.rep_active b)
  change z (D.lab (D.rep b))=z a at base
  rw [D.rep_lab] at base
  change z b=z a at base
  unfold z at base ⊢
  omega
end Hex.Honey.World
