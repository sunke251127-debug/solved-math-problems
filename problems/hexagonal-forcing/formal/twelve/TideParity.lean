import TideCycle

/-! A parity obstruction by counting even residues. An odd half-increment needs at least ten of them. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxHeartbeats 4800000
variable {a b c t : ℤ}

def evens (s : Scale) := modes.filter fun m => decide (origin s m%2=0)

theorem evens_mod (a b c : ℤ) : evens (a,b,c)=evens (a%2,b%2,c%2) := by
  unfold evens
  congr 1
  funext m
  have e : origin (a,b,c) m%2=origin (a%2,b%2,c%2) m%2 := by
    let x := base m
    have h : origin (a,b,c) m = origin (a%2,b%2,c%2) m+
        2*(a/2*x.1+b/2*x.2.1+c/2*x.2.2) := by
      simp only [origin,dot,x,Int.emod_def]
      ring
    rw [h]
    omega
  rw [e]

theorem parity_box :
    ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, ∀ l ∈ List.range 2,
      9+(3*i+j+l)%2 ≤ (evens (i,j,l)).length := by decide +kernel

theorem parity_floor (a b c : ℤ) :
    9+(3*a+b+c)%2 ≤ ((evens (a,b,c)).length:ℤ) := by
  have q (x : ℤ) : (x%2).toNat ∈ List.range 2 := by rw [List.mem_range]; omega
  have h := parity_box _ (q a) _ (q b) _ (q c)
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (2:ℤ)≠0))] at h
  rw [evens_mod]
  omega

theorem even_bound (p : Separates (a,b,c)) (y : pitch (a,b,c)=2*t) (v : 0<t) :
    (evens (a,b,c)).length≤t.toNat := by
  let s : Scale := (a,b,c)
  let R := (Finset.range t.toNat).image (fun j : ℕ => 2*(j:ℤ))
  have q : ((evens s).map (symbol s)).Nodup :=
    (List.Sublist.map _ (show (evens s).Sublist modes from List.filter_sublist)).nodup (complete p).2
  have e : ((evens s).map (symbol s)).toFinset ⊆ R := by
    intro z hz
    obtain ⟨m,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have u := of_decide_eq_true (List.mem_filter.mp h).2
    have l := Int.emod_nonneg (origin s m) (show 2*t≠0 by omega)
    have r := Int.emod_lt_of_pos (origin s m) (show 0<2*t by omega)
    have eq : (origin s m)%(2*t)=origin s m-2*(t*(origin s m/(2*t))) := by
      rw [Int.emod_def]; ring
    rw [symbol,show pitch s=2*t from y]
    refine Finset.mem_image.mpr ⟨(origin s m%(2*t)/2).toNat,?_,?_⟩
    · rw [Finset.mem_range]
      omega
    omega
  have f := (Finset.card_le_card e).trans (show R.card≤t.toNat from
    Finset.card_image_le.trans (by simp))
  rw [List.toFinset_card_of_nodup q,List.length_map] at f
  exact f

theorem parity_step (p : Separates (a,b,c)) (y : pitch (a,b,c)=2*t) (v : 0<t) :
    9+t%2≤t := by
  have u := parity_floor a b c
  have w := even_bound p y v
  simp only [pitch,dot] at y
  omega

theorem by_parity (p : Separates (a,b,c)) (h : 0<pitch (a,b,c)) :
    20≤pitch (a,b,c) := by
  have e : pitch (a,b,c)=2*(3*a+b+c) := by simp only [pitch,dot]; omega
  have u := parity_step p e (by omega)
  omega

end Shores.Grading

end Hex.Honey
