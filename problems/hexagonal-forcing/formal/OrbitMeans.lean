import OrbitCount
import TwinChoices

/-! Number of possible means and multiplicity of a single mean.
Counting unnormalized first moments gives the same classification
because all joint optimizers at a given order have the same mass. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {W L : List ℕ} {n m r i j a b c d k : ℕ}

open Charge
open scoped Classical

noncomputable def value (k : ℕ) (W : List ℕ) := slope (output k W)

theorem mean_iff (k : ℕ) (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) : value k W=value k L ↔ twins W L := by
  rw [value,value,slope_fold k x y u v,twins_iff x,parallel_fold n u (by omega)]

theorem mean_reps (n r k : ℕ) (u : r≤3) :
    (words (n+1) r).image (value k)=(packs (·≤·) (n+1) r).image (value k) := by
  ext t
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨W,h,rfl⟩
    obtain ⟨x,y⟩ := words_iff.mp h
    obtain ⟨L,e,s,p,z⟩ := sorted_rep W
    exact ⟨L,mem_packs.mpr ⟨e.trans x,s.trans y,p⟩,
      ((mean_iff k x (e.trans x) (by omega) s.symm).mpr z).symm⟩
  rintro ⟨W,h,rfl⟩
  exact ⟨W,(mem_filter.mp h).1,rfl⟩

theorem mean_size (n k : ℕ) (u : r≤3) :
    ((words (n+1) r).image (value k)).card=meanCount (n+1) r := by
  rw [mean_reps n r k u,card_image_of_injOn,mean_count _ u]
  intro W h L g z
  obtain ⟨x,y,w⟩ := mem_packs.mp h
  obtain ⟨e,f,l⟩ := mem_packs.mp g
  exact sorted_unique (x.trans e.symm) w l ((mean_iff k x e (by omega) (by omega)).mp z)

theorem count_cousins (k : ℕ) (l : W.length=n+1) (u : W.sum≤3) :
    ((cousins W).image (readout k)).card=2^(asym W-1) := by
  have e := orbit_size (cousins W) (readout k) (fun _ => cousin_reverse) (by
    intro L p V q
    obtain ⟨a,b,_⟩ := mem_cousins.mp p
    obtain ⟨c,d,_⟩ := mem_cousins.mp q
    exact spectrum_iff k (a.trans l) (c.trans l) (by omega) (by omega))
  rw [cousins_size] at e
  by_cases h : W.reverse=W
  · have z : ((cousins W).filter fun L => L.reverse=L)={W} := by
      ext L
      rw [mem_filter,mem_singleton]
      exact ⟨fun t => (cousin_fixed t.1 t.2).symm,by rintro rfl;exact ⟨cousin_self _,h⟩⟩
    have q := (asym_eq_zero W).mpr h
    rw [q,pow_zero,z,card_singleton] at e
    rw [q,Nat.zero_sub,pow_zero]
    omega
  have z : ((cousins W).filter fun L => L.reverse=L)=∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun L p => ?_
    obtain ⟨q,g⟩ := mem_filter.mp p
    exact h (by rw [cousin_fixed q g,g])
  have w : 0<asym W := Nat.pos_of_ne_zero fun y => h ((asym_eq_zero W).mp y)
  have t : (2:ℕ)^asym W=2^(asym W-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel w]
  rw [z,card_empty,t] at e
  omega

end Hex.Honey.Radial