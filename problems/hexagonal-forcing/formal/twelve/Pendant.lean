import DuoImage

/-! Small connected pieces with a single external neighbour. The extra local test distinguishes spurious cuts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Pendants
variable {A B K S T U V X Y : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt}


def EndAt (U : Finset Pt) (x y : Pt) : Prop := ∀ z ∈ U, Adj x z → z=y

def Mouth (U : Finset Pt) (p : Pt) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x≠y ∧ Adj p x ∧ Adj p y ∧ (EndAt U x y ∨ EndAt U y x ∨
    ∃ z ∈ U, Adj x z ∧ Adj y z)

def BoundaryAt (A U : Finset Pt) (p : Pt) : Prop :=
  ∀ x ∈ U, ∀ y ∈ A, Adj x y → y ∉ U → y=p

structure Pendant (A U : Finset Pt) (p : Pt) : Prop where
  sub : U ⊆ A
  outside : p ∈ A
  omitP : p ∉ U
  linked : Meets U
  boundary : BoundaryAt A U p
  mouth : Mouth U p

theorem chart_back (F : Chart c) (a : Adj (F.f x) (F.f y)) : Adj x y := by
  have z := F.inverse.adj a
  rwa [F.undo,F.undo] at z

theorem image_connected (F : Chart c) (g : Meets U) : Meets (U.image F.f) := by
  intro P step a i h b j
  obtain ⟨x,m,rfl⟩ := mem_image.mp i
  obtain ⟨y,n,rfl⟩ := mem_image.mp j
  exact g (fun t => P (F.f t))
    (fun v l w k u => step _ (mem_image_of_mem _ l) _ (mem_image_of_mem _ k) (F.adj u))
    x m h y n

theorem EndAt.map (a : EndAt U x y) (F : Chart c) :
    EndAt (U.image F.f) (F.f x) (F.f y) := by
  intro r h d
  obtain ⟨z,m,rfl⟩ := mem_image.mp h
  exact congrArg F.f (a z m (chart_back F d))

theorem Mouth.map (a : Mouth U p) (F : Chart c) :
    Mouth (U.image F.f) (F.f p) := by
  obtain ⟨x,i,y,j,n,u,v,q⟩ := a
  refine ⟨_,mem_image_of_mem _ i,_,mem_image_of_mem _ j,F.ne n,F.adj u,F.adj v,?_⟩
  rcases q with h|h|⟨z,m,g,d⟩
  · exact .inl (h.map F)
  · exact .inr (.inl (h.map F))
  exact .inr (.inr ⟨_,mem_image_of_mem _ m,F.adj g,F.adj d⟩)

theorem Pendant.map (a : Pendant A U p) (F : Chart c) :
    Pendant (A.image F.f) (U.image F.f) (F.f p) := by
  refine ⟨image_mono _ a.sub,mem_image_of_mem _ a.outside,?_,image_connected F a.linked,
    ?_,a.mouth.map F⟩
  · intro h
    obtain ⟨y,w,u⟩ := mem_image.mp h
    exact a.omitP (F.inj u ▸ w)
  intro u m v n d g
  obtain ⟨x,i,rfl⟩ := mem_image.mp m
  obtain ⟨y,j,rfl⟩ := mem_image.mp n
  exact congrArg F.f (a.boundary x i y j (chart_back F d) (fun h => g (mem_image_of_mem _ h)))

theorem Pendant.enter (a : Pendant A U p) (g : Meets V) (f : V ⊆ A)
    (s : x ∈ V) (b : x ∈ U) (d : p ∉ V) : V ⊆ U := by
  intro y m
  apply g (fun v => v ∈ U) _ x s b y m
  intro v _ w j n h
  by_contra k
  exact d (a.boundary v h w (f j) n k ▸ j)

end Pendants
end Hex.Honey
