import OneMass

/-! The second extremal problem is defined without a chosen matching,
representative or certificate. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
variable {h n m d k : ℕ} {A : Finset Pt} {L : List Pt} {p : Poly}

theorem mass_exists (hk : 1 ≤ k) : ∃ t, ∃ A, Optimal A k ∧ (maxima A).card=t := by
  obtain ⟨A,x,y,z,v⟩ := (graph_minimum hk).1
  exact ⟨_,A,⟨y,z,v,x⟩,rfl⟩

noncomputable def J (k : ℕ) := if t : 1 ≤ k then Nat.find (mass_exists t) else 0

theorem J_spec (hk : 1 ≤ k) : ∃ A, Optimal A k ∧ (maxima A).card=J k := by
  rw [J,dif_pos hk]
  exact Nat.find_spec (mass_exists hk)

theorem J_le (hk : 1 ≤ k) (x : Optimal A k) : J k ≤ (maxima A).card := by
  rw [J,dif_pos hk]
  exact Nat.find_min' _ ⟨_,x,rfl⟩

def JointOptimal (A : Finset Pt) (k : ℕ) := Optimal A k ∧ (maxima A).card=J k

theorem J_one : J 1=2 := by
  obtain ⟨A,a,f⟩ := J_spec (k:=1) le_rfl
  exact f.symm.trans (size_one a).1

namespace Grow
variable {T S : Stock} {t : ℕ}

def JointCatalogue (S : Stock) (k n : ℕ) : Prop :=
  S.length=n ∧ (∀ L ∈ S, JointOptimal L.toFinset k) ∧
  ∀ A, JointOptimal A k ↔ ∃! i : Fin S.length, Congruent (S.get i).toFinset A

theorem joint_of (pos : 1 ≤ k) (c : Catalogue T k n)
    (a : ∀ L ∈ T, m ≤ (maxima L.toFinset).card ∧
      ((maxima L.toFinset).card=m → L ∈ S))
    (b : ∀ L ∈ S, Optimal L.toFinset k ∧ (maxima L.toFinset).card=m)
    (len : S.length=t) (live : 0 < t) (nd : (S.map mark2).Nodup) :
    J k=m ∧ JointCatalogue S k t := by
  have cover {A} (h : Optimal A k) : Within T A := by
    obtain ⟨i,g,_⟩ := (c.2.2 _).mp h
    exact ⟨_,List.get_mem _ _,g⟩
  have z : J k=m := by
    obtain ⟨A,x,y⟩ := J_spec pos
    obtain ⟨L,f,g⟩ := cover x
    let i : Fin S.length := ⟨0,by omega⟩
    obtain ⟨u,v⟩ := b _ (List.get_mem S i)
    exact le_antisymm ((J_le pos u).trans v.le)
      ((a L f).1.trans (g.max_count.symm.trans y).le)
  refine ⟨z,len,fun L h => ?_,fun A => ⟨fun x => ?_,?_⟩⟩
  · rw [JointOptimal,z]
    exact b L h
  · obtain ⟨L,f,g⟩ := cover x.1
    have w := (a L f).2 (g.max_count.symm.trans (x.2.trans z))
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp w
    refine ⟨i,g,fun j p => ?_⟩
    have y : mark2 (S.get j)=mark2 (S.get i) := (p.trans g.symm).invariant
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=j.val) (j:=i.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using y
  rintro ⟨i,e,_⟩
  obtain ⟨w,u⟩ := b _ (List.get_mem _ i)
  exact ⟨e.convey w,e.max_count.trans (u.trans z.symm)⟩

theorem joint1 : JointCatalogue bests1 1 1 := by
  have s (A) : JointOptimal A 1 ↔ Optimal A 1 :=
    ⟨And.left,fun g => ⟨g,(size_one g).1.trans J_one.symm⟩⟩
  exact ⟨rfl,fun L h => (s _).mpr (catalogue1.2.1 L h),
    fun A => (s A).trans (catalogue1.2.2 A)⟩

end Grow
end Hex.Honey
