import DeepCells

/-! Exact parametrization of the cycle space on internal vertices.
The map is linear for symmetric difference, even in the disconnected case. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

open scoped symmDiff

def coreEdges (A : Finset Pt) :=
  (edges A).filter (fun e => net.left e ∈ buried A ∧ net.right e ∈ buried A)

def coreCycles (A : Finset Pt) :=
  (coreEdges A).powerset.filter fun F => net.trace (buried A) F=∅

theorem core_iff : F ∈ coreCycles A ↔
    F ⊆ coreEdges A ∧ ∀ v, net.degree F v % 2=0 := by
  rw [coreCycles,mem_filter,mem_powerset]
  refine and_congr_right fun h => ?_
  constructor
  · intro t v
    by_cases b : v ∈ buried A
    · by_contra n
      have w : v ∈ net.trace (buried A) F := mem_filter.mpr ⟨b,by omega⟩
      rw [t] at w
      exact notMem_empty _ w
    have r : F.filter (net.hit v)=∅ := by
      ext e
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨m,k⟩
      obtain ⟨l,g⟩ := (mem_filter.mp (h m)).2
      exact b (k.elim (fun d => d ▸ l) (fun d => d ▸ g))
    simp [Net.degree,r]
  · intro ev
    ext v
    simp [Net.trace,ev]

theorem rim_core (s : S ⊆ enclosed A A) : rim S ∈ coreCycles A := by
  refine core_iff.mpr ⟨?_,even_rim _⟩
  intro e m
  obtain ⟨p,h,i,_,rfl⟩ := mem_rim.mp m
  obtain ⟨b,w⟩ := in_enclosed.mp (s h)
  refine mem_filter.mpr ⟨has_edge b i,?_⟩
  rcases side_ends p i with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;>
    exact ⟨w.at_corner b _,w.at_corner b _⟩

theorem Flat.core_unique (a : Flat A) (h : F ∈ coreCycles A) :
    ∃! S, S ⊆ enclosed A A ∧ rim S=F := by
  obtain ⟨s,v⟩ := core_iff.mp h
  obtain ⟨x,m⟩ := some_vertex a.non
  obtain ⟨U,u,rfl⟩ := a.fill x m (Net.mem_cycles.mpr
    ⟨s.trans (filter_subset ..),fun z _ _ => v z⟩)
  refine ⟨U,⟨?_,rfl⟩,fun _ w => rim_injective w.2⟩
  intro p b
  refine in_enclosed.mpr ⟨u b,?_⟩
  intro i
  by_contra n
  have l : side p i ∈ rim U := (side_rim ..).mpr (.inl ⟨b,mt (@u _) n⟩)
  obtain ⟨d,f⟩ := (mem_filter.mp (s l)).2
  have k : corner p i ∈ buried A := ((side_hit ..).mpr (.inl rfl)).elim
    (fun q => q ▸ d) (fun q => q ▸ f)
  exact n (((star_full (u b) i).mp (in_buried.mp k)).1)

theorem Flat.core_rank (a : Flat A) :
    coreCycles A=(enclosed A A).powerset.image rim ∧
    (coreCycles A).card=2^(enclosed A A).card := by
  have t : coreCycles A=(enclosed A A).powerset.image rim := by
    ext F
    rw [mem_image]
    constructor
    · intro m
      obtain ⟨S,⟨s,h⟩,_⟩ := a.core_unique m
      exact ⟨S,mem_powerset.mpr s,h⟩
    rintro ⟨S,b,rfl⟩
    exact rim_core (mem_powerset.mp b)
  exact ⟨t,by rw [t,card_image_of_injective _ rim_injective,card_powerset]⟩
end Hex.Honey
