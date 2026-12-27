import Chart
import Clique
import EndEquality

namespace Hex.Honey
open Finset
theorem six_shuffle {f : I → I} (s : Function.Surjective f) (m : Mask) :
    six (fun i => m (f i))=six m := by
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp s)
  rw [← sum_mask,← sum_mask]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem Paired.both {i j k : I} (h : Paired i j k) (P : I → Prop) :
    (P i ∧ P (i+1)) ↔ (P j ∧ P k) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact and_comm

namespace Chart
variable {c : Bool} (F : Chart c) {T R : Finset Pt} {p : Pt}
def mask (T : Finset Pt) (p : Pt) : Mask := fun i => decide (F.f (p+dir i) ∈ T)

theorem mask_eq (T : Finset Pt) (p : Pt) :
    F.mask T p = fun i => ringBits T (F.f p) (F.d i) := by
  funext i; simp only [ringBits,mask,F.move]

theorem degree (T : Finset Pt) (p : Pt) : degreeA T (F.f p)=six (F.mask T p) := by
  rw [degree_six,F.mask_eq,six_shuffle F.reach]

theorem black (T : Finset Pt) (p : Pt) :
    six (fullAt (ringBits T (F.f p)) (!c))=six (fullAt (F.mask T p) true) := by
  rw [← six_shuffle F.corners,F.mask_eq]
  refine congrArg six (funext fun i => Bool.eq_iff_iff.mpr ?_)
  have h := (F.angle i).both (fun j => ringBits T (F.f p) j=true)
  simp only [fullAt,Bool.and_eq_true,beq_iff_eq,and_assoc,F.shade,h]
  cases c <;> cases tint i <;> simp

theorem local_cap (E : EndEquality T R c) (m : F.f p ∈ T) :
    six (F.mask T p) ≤ 2+six (fullAt (F.mask T p) true) := by
  have a := (E.tight_cell m).1
  rw [← degree_six,F.degree,F.black] at a
  omega

theorem buried_mark (h : F.f p ∈ T) (i : I) (l : tint i=false)
    (a : F.f (p+dir i) ∈ T) (b : F.f (p+dir (i+1)) ∈ T) :
    corner (F.f p) (F.a i) ∈ colour (buried T) c := by
  rw [in_colour,in_buried,star_full h,corner_tint,F.shade,l]
  exact ⟨((F.angle i).both (fun j => F.f p+dir j ∈ T)).mpr
    ⟨by rwa [F.move],by rwa [F.move]⟩,rfl⟩

/- A free apex of terminal colour next to an occupied side cannot
remain unused. -/
set_option maxHeartbeats 4000000 in
theorem beside_fill (E : EndEquality T R c) (m : F.f p ∈ T)
    (i j : I) (l : tint i=false) (n : j+1=i ∨ i+1+1=j)
    (a : F.f (p+dir j) ∈ T) :
    F.f (p+dir i) ∈ T ∪ R ∨ F.f (p+dir (i+1)) ∈ T ∪ R := by
  by_contra! z
  have t := ((F.angle i).both (fun j => F.f p+dir j ∉ T ∪ R)).mpr
    ⟨by rw [F.move];exact z.1,by rw [F.move];exact z.2⟩
  simp only [mem_union,not_or] at t
  have u : corner (F.f p) (F.a i) ∈ missed T R c := by
    rw [missed,mem_sdiff,in_colour,in_apex,star_size m,corner_tint,F.shade,l,corner_verts]
    simp [t,disjoint_left.mp E.apart m]
  have s := (E.spike m _).mp u
  have y : Adj (F.f p+dir (F.d i)) (F.f p+dir (F.d j)) ∨
      Adj (F.f p+dir (F.d (i+1))) (F.f p+dir (F.d j)) := by
    rw [F.move,F.move,F.move]
    rcases n with rfl|rfl
    · exact .inl (F.adj (next_adj ..).symm)
    · exact .inr (F.adj (next_adj ..))
  rw [adjacent_dir,adjacent_dir] at y
  have q : ∀ i j k v : I, Paired i j k →
      (j+1=v ∨ v+1=j) ∨ k+1=v ∨ v+1=k →
      v=i-1 ∨ v=i ∨ v=i+1 ∨ v=i+1+1 := by decide +kernel
  have b := (true_bits T (F.f p) (F.d j)).mpr (by rwa [F.move])
  simp only [spikeAt,freeAt,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at s
  rcases q _ _ _ _ (F.angle i) y with h|h|h|h <;> rw [h] at b <;> grind
end Chart
end Hex.Honey
