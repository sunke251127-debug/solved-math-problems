import BinaryMirror
import FamilyIff
import TwinClasses

/-! Exact class count in the family. These are lower bounds on
the number of unlabelled optima with this spectrum. -/
namespace Hex.Honey.Charge
open Finset Series Signal
open scoped Classical

def swaps (b : Bool) (n : ℕ) :=
  (binary (n+1) \ pal b (n+1)).image (coded b)

variable {n r : ℕ} {b : Bool} {W : Signal 0}

theorem in_swaps : W ∈ swaps b n ↔
    ∃ L : List Bool, L.length=n+1 ∧ reflectWord b L ≠ L ∧ W=coded b L := by
  rw [swaps,mem_image]
  constructor
  · rintro ⟨L,h,rfl⟩
    obtain ⟨a,g⟩ := mem_sdiff.mp h
    exact ⟨L,in_binary.mp a,fun e => g (in_pal.mpr ⟨in_binary.mp a,e⟩),rfl⟩
  rintro ⟨L,m,g,rfl⟩
  exact ⟨_,mem_sdiff.mpr ⟨in_binary.mpr m,fun e => g (in_pal.mp e).2⟩,rfl⟩

theorem swaps_card (b : Bool) (n : ℕ) :
    (swaps b n).card+(pal b (n+1)).card=2^(n+1) := by
  have t : Set.InjOn (coded b) ↑(binary (n+1) \ pal b (n+1)) := by
    have g : ∀ L ∈ binary (n+1) \ pal b (n+1), L ≠ [] := by
      intro L l e
      have h := in_binary.mp (mem_sdiff.mp l).1
      simp [e] at h
    exact fun x a y m => coded_inv (g _ a) (g _ m)
  rw [swaps,card_image_iff.mpr t,pal,card_sdiff_add_card_eq_card (filter_subset ..),binary_card]

theorem no_both (h : 0<n) : Disjoint (swaps false n) (swaps true n) := by
  apply disjoint_left.mpr
  intro W u v
  obtain ⟨L,l,_,rfl⟩ := in_swaps.mp u
  obtain ⟨K,_,_,e⟩ := in_swaps.mp v
  have d := coded_len false L (by intro z;simp [z] at l)
  have x := coded_pure false L
  have y := coded_pure true K
  rw [← e] at y
  generalize coded false L=W at d x y
  cases W with
  | beginAt a => simp [Signal.len] at d;omega
  | add i p =>
    have a : i.val < 4 := x.1.2
    have b : 4 ≤ i.val := y.1
    omega

theorem swaps_iff {W : Signal 0} (h : 0<n) :
    W ∈ basic.paired n ↔ ∃ b, W ∈ swaps b n := by
  rw [Atlas.paired,mem_filter,in_pool]
  constructor
  · rintro ⟨l,V,g,m⟩
    obtain ⟨k,c⟩ := basic.in_fiber.mp g
    obtain a|⟨b,L,i,u,v⟩ := (family_iff (by omega) (l.trans k.symm)).mp c
    · exact (m a.symm).elim
    rw [l] at i
    exact ⟨b,in_swaps.mpr ⟨L,i,fun y => m (by rw [v,y,← u]),u⟩⟩
  rintro ⟨b,y⟩
  obtain ⟨L,l,t,rfl⟩ := in_swaps.mp y
  have d : L ≠ [] := by intro z;simp [z] at l
  have e : reflectWord b L ≠ [] := by simpa [reflectWord] using d
  have x := coded_len b L d
  have z := coded_len b _ e
  rw [len_reflect] at z
  exact ⟨by omega,coded b (reflectWord b L),basic.in_fiber.mpr
    ⟨by omega,(coded_turn b L d).congruent⟩,fun m => t (coded_inv e d m)⟩

theorem paired_card (h : 0<n) :
    (basic.paired n).card+2*2^((n+1)/2)=2*2^(n+1) := by
  have p : basic.paired n=swaps false n ∪ swaps true n := by
    ext W
    rw [swaps_iff h,mem_union,Bool.exists_bool]
  rw [p,card_union_of_disjoint (no_both h)]
  have := swaps_card false n
  have := swaps_card true n
  have := pal_total n
  omega

def familyCount (r n : ℕ) :=
  if r=0 then 2*6^n+2^((n+1)/2)-2^(n+1) else seeds r*6^n

theorem zero_count (h : 0<n) : (basic.classes n).card=familyCount 0 n := by
  have a := basic.identity h
  rw [pool_card,show seeds 0=2 by rfl] at a
  have y := paired_card h
  rw [familyCount,if_pos rfl]
  omega

theorem extra_count (D : Atlas r) (hr : 0<r) (h : 0<n) :
    (D.classes n).card=familyCount r n := by
  have f : D.paired n=∅ := by
    apply eq_empty_of_forall_notMem
    intro W y
    obtain ⟨m,V,v,t⟩ := mem_filter.mp y
    obtain ⟨k,c⟩ := D.in_fiber.mp v
    have l := in_pool.mp m
    exact t (D.residue_inj hr (by omega) (l.trans k.symm) c).symm
  have a := D.identity h
  rw [pool_card,f,card_empty] at a
  rw [familyCount,if_neg hr.ne']
  omega

end Hex.Honey.Charge
