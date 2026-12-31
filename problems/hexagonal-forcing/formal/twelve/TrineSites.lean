import TrineBoundary

/-! A bijection between a short list of certified labels and all
terminal contacts of an old region. This part works for any prefix. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d k : ℕ} {T : QuotientData h n m d} {R : Matrix m}
  {A S : List Pt} {o p : Pt} {D : World} {x y : Fin m}

abbrev PortList (m : ℕ) := List (Fin m × List Pt)

def ListedPorts (A : List Pt) (R : Matrix m) (f : V → Fin m) (o : Pt)
    (S : List Pt) (L : PortList m) (q j t : ℕ) : Prop :=
  L.toFinset.card=q ∧
  (∀ u ∈ L, ∀ v ∈ L, u.1=v.1 → u=v) ∧
  (∀ u ∈ L, ListedRoom A R f o u.1 u.2 ∧ ∃ z ∈ S, ∃ b : I, z+dir b ∈ u.2) ∧
  (L.toFinset.filter (fun u => 4≤u.2.toFinset.card)).card=j ∧
  (L.toFinset.filter (fun u => u.2.toFinset.card=6)).card=t

namespace World

def PortNumbers (D : World) (i : D.Area) (q j t : ℕ) :=
  (D.figures i).q=q ∧ (D.joint i).card=j ∧ (D.joint i ∩ D.forks 3).card=t

end World
variable {L : PortList m} {q j t : ℕ}

theorem TrineCopy.count_ports (a : TrineCopy T A R o D) (hk : 3≤k) (best : Optimal D.A k)
    {i : D.Area} (z : i.val=S.toFinset) (cnt : (D.figures i).q=q)
    (v : ListedPorts A R T.block o S L q j t) :
    D.PortNumbers i q j t := by
  obtain ⟨sz,unique,contacts,n2,n3⟩ := v
  have pick (x : ↥L.toFinset) :
      ∃ u ∈ D.split.neighbors i, u.val=oldBlock T D x.val.1 ∧
        D.room u.val=x.val.2.toFinset := by
    obtain ⟨w,g⟩ := contacts x.val (List.mem_toFinset.mp x.property)
    obtain ⟨u,e,h⟩ := a.entire_room w
    exact ⟨u,D.touch_by_lists z h g,e,h⟩
  choose f s r w using pick
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (unique _ (List.mem_toFinset.mp x.property) _
      (List.mem_toFinset.mp y.property) (a.faithful
        ((r x).symm.trans ((congrArg Subtype.val e).trans (r y)))))
  have onto : univ.image f=D.split.neighbors i := by
    apply eq_of_subset_of_card_le
    · intro x m
      obtain ⟨y,_,rfl⟩ := mem_image.mp m
      exact s y
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,sz]
    exact cnt.le
  have val (x : ↥L.toFinset) : x.val.2.toFinset.card=2*D.numRegion (f x) := by
    rw [← w x,D.gate_size hk best.2.2.1 best.2.2.2]
  have count (V : Fin m × List Pt → Prop) [DecidablePred V] (M : Finset D.Gate)
      (sub : M ⊆ D.split.neighbors i) (e : ∀ x : ↥L.toFinset, V x.val ↔ f x ∈ M) :
      (L.toFinset.filter V).card=M.card := by
    refine card_bij (fun x m => f ⟨x,(mem_filter.mp m).1⟩) ?_ ?_ ?_
    · exact fun x b => (e ⟨x,(mem_filter.mp b).1⟩).mp (mem_filter.mp b).2
    · exact fun _ _ _ _ y => congrArg Subtype.val (inj y)
    intro y h
    obtain ⟨x,_,rfl⟩ := mem_image.mp (onto.symm ▸ sub h : y ∈ univ.image f)
    exact ⟨x.val,mem_filter.mpr ⟨x.property,(e x).mpr h⟩,rfl⟩
  refine ⟨cnt,?_,?_⟩
  · rw [← n2]
    symm
    apply count _ _ (filter_subset ..)
    intro x
    rw [mem_filter,and_iff_right (s x),val]
    omega
  rw [← n3]
  symm
  apply count _ _ (inter_subset_left.trans (filter_subset ..))
  intro x
  rw [mem_inter,mem_filter,and_iff_right (s x),D.at_fork,val]
  omega

end Hex.Honey
