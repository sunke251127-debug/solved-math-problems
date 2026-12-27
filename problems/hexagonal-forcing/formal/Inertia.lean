import SmallCover

/-! Noncongruence by exact second moments. The invariant is only used in
the direction where different values imply inequivalence. -/
namespace Hex.Honey
open Finset

def radius2 (p : Pt) : ℤ := p.1*p.1+p.2*p.2+p.1*p.2

theorem Pose.distance (g : Pose) (p q : Pt) :
    radius2 (g.map p-g.map q)=radius2 (p-q) := by
  rcases g with ⟨x,i,m⟩
  simp only [map,add_sub_add_left_eq_sub]
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;> cases m <;> simp [radius2,Chart.rot] <;> ring

def inertia (A : Finset Pt) := ∑ p ∈ A, ∑ q ∈ A, radius2 (p-q)

theorem Congruent.invariant {A B} (h : Congruent A B) : inertia A=inertia B := by
  obtain ⟨g,rfl⟩ := pose_iff.mp h
  unfold inertia
  rw [sum_image (fun _ _ _ _ e => g.injective e)]
  apply sum_congr rfl
  intro p _
  rw [sum_image (fun _ _ _ _ e => g.injective e)]
  exact sum_congr rfl fun q _ => (g.distance ..).symm

namespace Grow
def mark2 (L : List Pt) := inertia L.toFinset

/-- Exactly n classes. Every representative occurs, and every optimum
belongs to one and only one class. -/
def Catalogue (T : Stock) (k n : ℕ) : Prop :=
  T.length=n ∧ (∀ L ∈ T, Optimal L.toFinset k) ∧
  ∀ A, Optimal A k ↔ ∃! i : Fin T.length, Congruent (T.get i).toFinset A

theorem catalogue_of {T : Stock} {k n : ℕ} (len : T.length=n)
    (positive : ∀ L ∈ T, Optimal L.toFinset k)
    (cover : ∀ {A}, Optimal A k → Within T A)
    (nd : (T.map mark2).Nodup) : Catalogue T k n := by
  refine ⟨len,positive,fun A => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨L,m,g⟩ := cover h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    refine ⟨i,g,fun j f => ?_⟩
    have y : mark2 (T.get j)=mark2 (T.get i) := (f.trans g.symm).invariant
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=j.val) (j:=i.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using y
  rintro ⟨i,a,_⟩
  exact a.convey (positive _ (List.get_mem _ _))

theorem one_model {T : Stock} {k : ℕ} (hk : 1 ≤ k) (u : T.length=1)
    (cover : ∀ {A}, Optimal A k → Within T A) : Catalogue T k 1 := by
  obtain ⟨A,a,e,f,r⟩ := (graph_minimum hk).1
  obtain ⟨B,g,b⟩ := cover (A:=A) ⟨e,f,r,a⟩
  obtain ⟨L,eq⟩ := List.length_eq_one_iff.mp u
  subst T
  rw [List.mem_singleton] at g
  subst B
  refine catalogue_of rfl ?_ cover (by simp)
  intro Z m
  rw [List.mem_singleton.mp m]
  exact b.symm.convey ⟨e,f,r,a⟩

end Grow
end Hex.Honey
