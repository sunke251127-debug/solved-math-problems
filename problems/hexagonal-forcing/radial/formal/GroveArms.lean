import GroveLists

/-! An exact list for any given root sizes. Multiplication of two sets of monomials becomes an ordinary list of sums. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

def crowns (b j : ℕ) : List ℕ :=
  ((crop b (j-1) (j-1) 5).map fun v => b^j+v).dedup

def lineups (b : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | j :: r => (sums 0 (crowns b j) (lineups b r)).dedup

theorem lineups_in (p : Nursery M U) (b : ℕ) (r : List ℕ) (e : M=↑r) :
    number b U ∈ lineups b r := by
  induction r generalizing M U with
  | nil =>
    rw [show M=0 from e] at p
    rw [p.empty,lineups]
    exact List.mem_singleton.mpr rfl
  | cons a r ih =>
    obtain ⟨V,R,S,h,v,q,s,u⟩ := p.first (show M=a ::ₘ ↑r from e)
    rw [lineups,List.mem_dedup,sums_mem]
    refine ⟨b^a+number b R,?_,_,ih s rfl,?_⟩
    · rw [crowns,List.mem_dedup,List.mem_map,show a-1=V.sum by omega]
      exact ⟨_,q.listed b h (le_refl _),rfl⟩
    rw [u,number_cons,number_add]
    omega

theorem lineups_real {r : List ℕ} (h : ∀ i ∈ r, 0<i) (m : j ∈ lineups b r) :
    ∃ U, Nursery (↑r) U ∧ number b U=j := by
  induction r generalizing j with
  | nil =>
    rw [lineups,List.mem_singleton] at m
    exact ⟨_,Nursery.nil,m.symm⟩
  | cons a r ih =>
    have l := h a List.mem_cons_self
    rw [lineups,List.mem_dedup,sums_mem] at m
    obtain ⟨c,f,d,t,rfl⟩ := m
    rw [crowns,List.mem_dedup,List.mem_map] at f
    obtain ⟨g,y,rfl⟩ := f
    obtain ⟨W,V,w,k,q,rfl⟩ := (listed_iff (le_refl _)).mp y
    obtain ⟨S,s,rfl⟩ := ih (fun _ x => h _ (List.mem_cons_of_mem _ x)) t
    have z : W.sum+1=a := by omega
    refine ⟨a ::ₘ (V+S),?_,?_⟩
    · change Nursery (a ::ₘ ↑r) _
      rw [← z]
      exact Nursery.cons w k s
    rw [number_cons,number_add]
    omega

def views (n x y z : ℕ) := lineups (n+1) [x+y,x+z,x,y,z]

theorem view_iff (p : Shores.Five.Valid x y z) :
    j ∈ views n x y z ↔ ∃ U, Nursery (roots x y z) U ∧ number (n+1) U=j := by
  have h : ∀ i ∈ [x+y,x+z,x,y,z], 0<i := by
    intro i m
    unfold Shores.Five.Valid at p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    omega
  constructor
  · exact lineups_real h
  rintro ⟨U,g,rfl⟩
  exact lineups_in g _ _ rfl

end Forests
end Hex.Honey
