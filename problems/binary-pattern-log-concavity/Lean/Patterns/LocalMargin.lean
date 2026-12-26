import Patterns.LocalBelow

/-!
# Uniform separation by actual finite observations

The reference itself can be approximated by words. Consequently a
compact block of weights needs just a finite set of literal centers
strictly below the capped profile by a common positive margin.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def room (N : ℕ) : ℝ := 1 / ((N:ℝ) + 2)

def sample (P K N : ℕ) (z : ℝ) :=
  ∃ c : Center, c.fits P K ∧ c.p ≤ N ∧ c.k ≤ N ∧ c.n ≤ N ∧
    0 < c.row z c.k ∧ c.gap z + room N < bulk P z

variable {P K M N : ℕ} {t z : ℝ} {S : Set ℝ}

theorem room_pos (n : ℕ) : 0 < room n := by unfold room; positivity

theorem room_lt (n : ℕ) : room n < 1 := by
  unfold room
  exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem room_anti (h : M ≤ N) : room N ≤ room M := by
  unfold room
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem sample.mono (h : sample P K M z) (hle : M ≤ N) : sample P K N z := by
  obtain ⟨c,hc,hp,hk,hn,hi,hg⟩ := h
  exact ⟨c,hc,hp.trans hle,hk.trans hle,hn.trans hle,hi,
    (add_le_add_right (room_anti hle) _).trans_lt hg⟩

theorem sample.near (h : sample P K N t) (hp : 1 ≤ P) (ht : 0 < t) :
    ∀ᶠ z in 𝓝 t, sample P K N z := by
  obtain ⟨c,hc,hp',hk,hn,hi,hg⟩ := h
  have hs := (c.continuous_row c.k).continuousAt (x:=t) |>.eventually (lt_mem_nhds hi)
  have hh := ((c.gap_continuousAt hi).add (continuousAt_const (y:=room N))).eventually_lt
    (bulk_continuous hp ht) hg
  filter_upwards [hs,hh] with z hz he
  exact ⟨c,hc,hp',hk,hn,hz,he⟩

theorem sample_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) :
    Separated P K t ↔ ∃ N, sample P K N t := by
  constructor
  · intro he
    have hh : ∃ y ∈ values P K t, y < bulk P t :=
      he.elim (value_lt hp hk ht.le) id
    obtain ⟨_,⟨c,hc,hi,rfl⟩,hg⟩ := hh
    obtain ⟨m,hm⟩ := exists_nat_gt (1/(bulk P t-c.gap t))
    have h' : 1 / (bulk P t - c.gap t) < (m:ℝ) + 2 := by linarith
    have hh' := (div_lt_iff₀ (sub_pos.mpr hg)).mp h'
    refine ⟨m + c.n + c.p + c.k,?_⟩
    refine ⟨c,hc,by omega,by omega,by omega,hi,?_⟩
    have he' : room m < bulk P t - c.gap t := by
      rw [room,div_lt_iff₀ (by positivity)]
      linarith only [hh']
    linarith only [(room_anti (show m ≤ m+c.n+c.p+c.k by omega)).trans_lt he']
  rintro ⟨n,c,hc,_,_,_,hi,hg⟩
  exact .inr ⟨_,⟨c,hc,hi,rfl⟩,(lt_add_of_pos_right _ (room_pos n)).trans hg⟩

theorem uniform_sample (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : IsCompact S) (hs' : S ⊆ Ioi 0)
    (he : ∀ z ∈ S, Separated P K z) : ∃ N, ∀ z ∈ S, sample P K N z := by
  let A := fun n => {z | sample P K n z}
  have hd : Directed (· ⊆ ·) (fun n => interior (A n)) := by
    intro m n
    exact ⟨max m n,interior_mono fun _ h => sample.mono h (le_max_left _ _),
      interior_mono fun _ h => sample.mono h (le_max_right _ _)⟩
  have hc : S ⊆ ⋃ n, interior (A n) := by
    intro z hz
    obtain ⟨n,hn⟩ := (sample_iff hp hk (hs' hz)).mp (he z hz)
    exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr (hn.near hp (hs' hz))⟩
  obtain ⟨n,hn⟩ := hs.elim_directed_cover _ (fun _ => isOpen_interior) hc hd
  exact ⟨n,fun z hz => (show z ∈ A n from interior_subset (hn hz))⟩

end Patterns.Weighted.LocalAxis
