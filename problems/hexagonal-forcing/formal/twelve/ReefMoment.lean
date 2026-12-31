import ReefMotion

/-! Group pages by the moment of their centres. Equal moments require the stronger joint test on the seats. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Reef
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

variable {R : Finset Pt → Prop} {V : List Page} {p q : Page}

abbrev Pile := ℤ × List Page

def Checked (g : Pile) := (∀ p ∈ g.2, mark2 p.base=g.1) ∧ g.2.Pairwise separate

theorem apart_stacks {U : List Pile} (l : V=U.flatMap Prod.snd)
    (w : ∀ p ∈ V, Swift.ReadPage R n m p)
    (a : ∀ g ∈ U, Checked g)
    (b : (U.map Prod.fst).Nodup) : V.Pairwise separate := by
  subst V
  refine List.pairwise_flatMap.mpr ⟨fun g e => (a g e).2,?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp b)
  intro g h i j f p s q t C u K v z
  have x := w p (List.mem_flatMap.mpr ⟨g,i,s⟩)
  have y := w q (List.mem_flatMap.mpr ⟨h,j,t⟩)
  have e : mark2 p.base=mark2 q.base := (x.retains y u v z).invariant
  rw [(a g i).1 p s,(a h j).1 q t] at e
  exact f e

theorem catalogue (w : ∀ p ∈ V, Swift.ReadPage R n m p)
    (b : V.Pairwise separate) (u : ∀ A, R A → Within (V.flatMap Page.stock) A) :
    Result R (V.flatMap Page.stock) (total (V.map Page.score)) := by
  refine ⟨⟨?_,List.pairwise_flatMap.mpr ⟨fun p i => (w p i).apart,b⟩,u⟩,
    total_stats _ _ _ (fun p i => (w p i).stats)⟩
  intro E h
  obtain ⟨p,i,b⟩ := List.mem_flatMap.mp h
  exact (w p i).valid E b

end Grow.Saddle.Gauge.Reef
end Hex.Honey
