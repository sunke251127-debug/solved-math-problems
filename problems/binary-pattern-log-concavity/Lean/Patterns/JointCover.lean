import Patterns.JointOptimal
import Patterns.JointDrop

/-!
# When one fixed center gives the minimum throughout a right interval

A finite list of columns is assumed to cover the strict violations.
It may contain all lengths. Away from validity, or after a downward
contact, one fixed finite center suffices on a full right interval.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Filter Topology

def RightCover (P K : ℕ) (t : ℝ) : Prop :=
  ∃ s : Set Center, s.Finite ∧ (∀ c ∈ s, c.fits P K) ∧
    ∀ᶠ z in 𝓝[>] t, covers P K s z

def fixedMinimum (P K : ℕ) (t : ℝ) : Prop :=
  ∃ c, ∀ᶠ z in 𝓝[>] t, optimizer P K c z

variable {P K : ℕ} {t : ℝ} {s : Set Center}

theorem covers.attained (h : covers P K s t) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : 0 ≤ t) (hx : t ∉ valid P K) (hs : s.Finite) (hf : ∀ c ∈ s, c.fits P K) :
    ∃ c, optimizer P K c t := by
  obtain ⟨d,N,hd,he⟩ := failure_neighborhood hp hk ht hx hs hf
  obtain ⟨hi,hg,hN⟩ := he.self_of_nhds
  have hc := h.truncate hp hk hf (d:=d) ⟨hd,hi,hg⟩ hN
  obtain ⟨c,hw⟩ := hc.exists_winner
  exact ⟨c,hw.global hc⟩

theorem fixed_of_failure (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t)
    (hx : t ∉ valid P K) (hl : RightCover P K t) : fixedMinimum P K t := by
  obtain ⟨s,hs,hf,h⟩ := hl
  obtain ⟨d,N,hd,he⟩ := failure_neighborhood hp hk ht hx hs hf
  apply eventual_optimizer (P:=P) (K:=K) (N:=max N d.n) ht
  filter_upwards [h,he.filter_mono nhdsWithin_le_nhds] with z hz h'
  exact hz.truncate hp hk hf (d:=d) ⟨hd,h'.1,h'.2.1⟩ h'.2.2

theorem fixed_of_downward (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hv : t ∈ valid P K) {d : Center} (hd : downward P K d t)
    (hl : RightCover P K t) : fixedMinimum P K t := by
  obtain ⟨s,hs,hf,h⟩ := hl
  obtain ⟨N,he⟩ := hd.dominates hp hk ht hv hs hf
  apply eventual_optimizer (P:=P) (K:=K) (N:=max N d.n) ht.le
  filter_upwards [h,he] with z hz h'
  exact hz.truncate hp hk hf h'.1 h'.2

theorem root_attained (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hl : RightCover P K t) :
    ∀ᶠ z in 𝓝[>] t, ∃ c, optimizer P K c z := by
  obtain ⟨s,hs,hf,h⟩ := hl
  filter_upwards [h,self_mem_nhdsWithin] with z hz hzt
  have hz' := (ht.trans (show t < z from hzt)).le
  have hx := (failure_iff hp hk hz').mpr (all_above hp hk ht he hzt)
  exact hz.attained hp hk hz' hx hs hf

theorem escapes.no_fixed (h : escapes P K t) : ¬fixedMinimum P K t := by
  rintro ⟨c,hc⟩
  obtain ⟨z,hz,he⟩ := (hc.and (h.optimizers c.n)).exists
  exact lt_irrefl _ (he c hz.1 hz.2.1 hz.2.2)

end Patterns.Weighted.Joint
