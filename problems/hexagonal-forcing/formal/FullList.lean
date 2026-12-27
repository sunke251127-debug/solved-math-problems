import PinMasks
import PatchRows
import LinkOrder
import Mass
import FrontDAG

/-! Recheck a proposed list of local states. The independent decision
DAG supplies its required length, so no uniqueness or coverage of the
output of a generator is assumed. -/
namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
variable {h n m d : ℕ} {T : QuotientData h n m d} {R : Matrix m}
   {hop : Fin m → Fin m → Fin d} {L : List Tag} {f : Fin m → Bool}
   {p : Poly} {rows : List (Row m)}

theorem number_of_choices (l : R.legal) (v : R.certify p rows=true) :
    (choices R.rel univ).card=Poly.total p := by
  have t : choices R.rel univ=(range p.length).biUnion (slice R.rel univ univ) := by
    ext I
    rw [in_choices,mem_biUnion]
    constructor
    · intro c
      let j := (openPins R.rel univ univ I).card
      have m : I ∈ slice R.rel univ univ j := slice_iff.mpr ⟨c,rfl⟩
      exact ⟨j,mem_range.mpr (by_contra fun y => (card_pos.mpr ⟨I,m⟩).ne'
        ((R.checked l v j).trans (zero_above p j (le_of_not_gt y)))),m⟩
    rintro ⟨_,_,q⟩
    exact (slice_iff.mp q).1
  rw [t,card_biUnion,← poly_mass]
  · exact sum_congr rfl (fun i _ => R.checked l v i)
  intro i _ j _ a
  apply disjoint_left.mpr
  intro I g v
  exact a ((slice_iff.mp g).2.symm.trans (slice_iff.mp v).2)

structure Accurate (R : Matrix m) (L : List Tag) : Prop where
  ok : ∀ t ∈ L, t.safe R
  diff : (L.map Tag.a).Nodup
  size : L.length=(choices R.rel univ).card

theorem certify_list (l : R.legal) (v : R.certify p rows=true)
    (a : ∀ t ∈ L, t.safe R) (b : (L.map Tag.a).Nodup)
    (e : L.length=Poly.total p) : Accurate R L := ⟨a,b,e.trans (number_of_choices l v).symm⟩

theorem Accurate.separate (x : Accurate R L) {s t : Tag} (u : s ∈ L.toFinset)
    (v : t ∈ L.toFinset) (e : value m s.a=value m t.a) : s=t := by
  have a := List.mem_toFinset.mp u
  have b := List.mem_toFinset.mp v
  have q := (agree_mask m s.a t.a).mpr e
  rw [(x.ok _ a).1,(x.ok _ b).1] at q
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ x.diff)).mp x.diff s a t b q

theorem bits_value (a : ℕ) : bits (decode m a)=value m a := by
  funext i
  simp [bits,value]

theorem Accurate.find (x : Accurate R L) (l : OrderStates R.rel f) :
    ∃ t ∈ L.toFinset, f=value m t.a := by
  let F := fun t : Tag => decode m t.a
  have inj : Set.InjOn F (↑L.toFinset) := by
    intro a u b v z
    apply x.separate u v
    exact (bits_value _).symm.trans ((congrArg bits z).trans (bits_value _))
  have sub : L.toFinset.image F ⊆ choices R.rel univ := by
    intro I h
    obtain ⟨t,k,rfl⟩ := mem_image.mp h
    rw [in_choices,closed_top]
    simpa only [F,bits_value] using Tag.order (x.ok _ (List.mem_toFinset.mp k))
  have e : L.toFinset.image F=choices R.rel univ := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_iff.mpr inj,List.toFinset_card_of_nodup (List.Nodup.of_map _ x.diff),x.size]
  let I := univ.filter fun i => f i=true
  have y : bits I=f := funext fun i => by simp [bits,I]
  have m : I ∈ choices R.rel univ := in_choices.mpr (closed_top.mpr (y.symm ▸ l))
  rw [← e] at m
  obtain ⟨t,k,h⟩ := mem_image.mp m
  exact ⟨t,k,y.symm.trans ((congrArg bits h.symm).trans (bits_value _))⟩

def label (T : QuotientData h n m d) (t : Tag) : State := value m t.a ∘ T.block

theorem Accurate.lists (x : Accurate R L) (a : T.Good) (b : T.links.accounts R hop) :
    Listing T.patch L.toFinset (label T) := by
  constructor
  · intro t u
    exact T.write a ((T.links.same_states R hop b _).mpr (Tag.order (x.ok _ (List.mem_toFinset.mp u))))
  · intro g h
    obtain ⟨f,k,e⟩ := T.read a g h
    obtain ⟨t,p,rfl⟩ := x.find ((T.links.same_states R hop b _).mp k)
    exact ⟨_,p,e⟩
  intro t u s v y
  apply x.separate u v
  funext i
  obtain ⟨p,q⟩ := T.rep a i
  have z := y _ p
  simpa only [label,Function.comp_apply,q] using z

end Hex.Honey.Charge
