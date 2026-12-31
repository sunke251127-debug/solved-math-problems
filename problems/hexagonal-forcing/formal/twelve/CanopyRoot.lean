import RootFlow
import EstuaryRanks

/-! A normal form for all large optima of residues three and zero. The first star is the only one that can have four leaves. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Canopy
open Estuary
variable {r u v : D.Area} {w : List ℕ} {S : List D.Area} {n m z : ℕ}


structure Center (D : World) (k : ℕ) (r : D.Area) : Prop where
  low : 3≤k
  opt : Optimal D.A k
  rooted : D.Rooted r
  flat : ∀ i, (D.figures i).D=0
  many : 1<Fintype.card D.Area
  count : 1+(D.downstream r).card+2*(D.hubSet r).card=Fintype.card D.Area

abbrev Profile := ℕ × ℕ × ℕ

def profiles (k : ℕ) : List Profile :=
  let n := (k-3)/4
  if (k-3)%4=0 then [(10,0,n)] else [(5,4,n-2),(10,2,n-1),(15,0,n)]

noncomputable def shape (D : World) (r : D.Area) : Profile :=
  (r.val.card,(D.downstream r).card,(D.hubSet r).card)

theorem ordinary_size (hk : 3≤k) (a : Optimal D.A k) (i : D.Area)
    (d : (D.figures i).D=0) (c : (D.figures i).q=4 ∨ (D.figures i).q=6 ∨
        (D.figures i).q=8) :
    (D.figures i).q=4 ∧ i.val.card=5 ∨
    (D.figures i).q=6 ∧ i.val.card=10 ∨ (D.figures i).q=8 ∧ i.val.card=15 := by
  obtain ⟨x,b,f⟩ := labels D hk a i
  rw [← b] at c ⊢
  rw [← f] at d
  generalize i.val.card=t at x c d ⊢
  have h : ∀ t ∈ sizes, defect t=0 → (ports t=4 ∨ ports t=6 ∨ ports t=8) →
      (ports t=4 ∧ t=5 ∨ ports t=6 ∧ t=10 ∨ ports t=8 ∧ t=15) := by decide +kernel
  exact h _ x d c

theorem one_extra (p : 0<n) (a : Optimal D.A (4*n+4)) :
    ∃ r, Center D (4*n+4) r ∧ shape D r ∈ profiles (4*n+4) := by
  have hk : 3≤4*n+4 := by omega
  obtain ⟨r,g,_⟩ := D.unique_gap a
  obtain ⟨s,w,_,v,j,e⟩ := D.one_root p a g
  have h := D.root_profile p a g
  have u : (D.hubSet r).card=(D.hubs.erase r).card := rfl
  have t := D.downstream_card r
  have l : Lower (OrderStates D.le) (4*n+4) := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have f := D.no_defects hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 (by omega)
  refine ⟨r,⟨hk,a,s,f,by omega,by omega⟩,?_⟩
  simp only [shape,profiles,if_neg (show (4*n+4-3)%4≠0 by omega),
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  have := ordinary_size hk a r j e
  omega

theorem zero_extra (p : 0<n) (a : Optimal D.A (4*n+3)) :
    ∃ r, Center D (4*n+3) r ∧ shape D r ∈ profiles (4*n+3) := by
  have hk : 3≤4*n+3 := by omega
  have l : Lower (OrderStates D.le) (4*n+3) := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have f := D.no_defects hk l z (by omega)
  have m := D.area_count_flat hk a f
  have b := D.binary_if_flat hk a f
  have v := D.gaps hk l z
  have all (i : D.Area) : D.gap i=0 := by
    have h := single_le_sum (f:=D.gap) (fun j _ => (D.gap_rule hk l z j).1) (mem_univ i)
    have := (D.gap_rule hk l z i).1
    omega
  have kind (i) := (D.gap_rule hk l z i).2.2 (all i)
  have w (i) : (D.figures i).q+2*(if i ∈ D.hubs then 1 else 0)=6 := by
    rcases kind i with u|u
    · rw [if_pos u.1,(D.atHub.mp u.1).1]
    rw [if_neg (show i ∉ D.hubs by
      intro t;have := (D.atHub.mp t).1;have := u.1;omega),u.1]
  have g : (∑ i, ((D.figures i).q+2*(if i ∈ D.hubs then 1 else 0)))=
      ∑ _ : D.Area, (6:ℕ) := sum_congr rfl (fun i _ => w i)
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,mul_one,card_univ] at g
  have c := D.total_ends
  have gates := (D.side_totals hk l z).1
  have h : D.hubs.card=n := by omega
  obtain ⟨r,_,y⟩ := exists_mem_notMem_of_card_lt_card
    (show D.hubs.card<(univ : Finset D.Area).card by rw [card_univ];omega)
  have q := w r
  rw [if_neg y] at q
  have g' := D.root_counts hk l z b r
  rw [World.demand,f,all] at g'
  have u : (D.hubSet r).card=n := by rw [hubSet,erase_eq_of_notMem y,h]
  have t := D.downstream_card r
  have d := D.separated (by omega) l
  obtain ⟨_,x,j⟩ := D.side_totals hk l z
  have s : D.Rooted r := ⟨d,b,D.valence_total d x j,fun i _ => kind i,
    fun _ => D.hub_rows hk a,fun i v => D.six_rows hk a v (D.joint_exists (by omega) i)⟩
  refine ⟨r,⟨hk,a,s,f,by omega,by omega⟩,?_⟩
  have := ordinary_size hk a r (f r) (by omega)
  simp only [shape,profiles,if_pos (show (4*n+3-3)%4=0 by omega),
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

theorem center (a : Optimal D.A k) (p : 7≤k) (z : (k-3)%4≤1) :
    ∃ r, Center D k r ∧ shape D r ∈ profiles k := by
  let n := (k-3)/4
  rcases (show k=4*n+3 ∨ k=4*n+4 by unfold n;omega) with e|e
  · exact e.symm ▸ zero_extra (n:=n) (by unfold n;omega) (e ▸ a)
  exact e.symm ▸ one_extra (n:=n) (by unfold n;omega) (e ▸ a)

end Canopy

end Hex.Honey.Books
