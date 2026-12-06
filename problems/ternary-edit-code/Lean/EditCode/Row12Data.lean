import EditCode.BitSearch
import EditCode.Row12Words
import EditCode.CatalogueData
import EditCode.FourCatalogue

namespace EditCode.Row12
open CatalogueData (Catalog)
open Row12Groups (makeWord)

abbrev K := Fin 7
abbrev Mid := Four.Vertex
abbrev Domains := Vector Nat 3

def bank : Vector Catalog 7 :=
  Vector.ofFn fun k => CatalogueData.buildCatalog (FourCatalogue.vertices k.val)

private def excluded (cat : Catalog) (pool : Nat) : List Mid → Nat
  | [] => 0
  | v::vs =>
    if pool.testBit v.val then excluded cat pool vs
    else cat.marks[v.val] ||| excluded cat pool vs

def allowed (cat : Catalog) (pool : Nat) : Nat :=
  let yes := 2^cat.entries.size-1
  yes ^^^ (yes &&& excluded cat pool (List.finRange 81))

theorem allowed_hit (cat : Catalog) (pool : Nat) (i : Nat) (hi : i < cat.entries.size)
    (has : ∀ v ∈ cat.entries[i], pool.testBit v.val = true) : (allowed cat pool).testBit i = true := by
  have no (vs : List Mid) : (excluded cat pool vs).testBit i = false := by
    induction vs with
    | nil => simp [excluded]
    | cons v vs ih =>
      by_cases hit : pool.testBit v.val = true
      · simp [excluded,hit,ih]
      · have ne : v ∉ cat.entries[i] := fun hv => hit (has v hv)
        simp [excluded,hit,ih,cat.marks_spec v i hi,ne]
  simp [allowed,no,Nat.testBit_two_pow_sub_one,hi]

def shift (s : Digit) := 243+81*s.val

def localPool (mask : Nat) (s : Digit) := mask >>> shift s

theorem local_hit {mask : Nat} {s : Digit} {v : Mid} (hit : (mask.testBit (makeWord s v).val) = true) :
    (localPool mask s).testBit v.val = true := by
  simpa only [localPool,Nat.testBit_shiftRight,shift,makeWord,Nat.add_comm v.val] using hit

abbrev PoolSet := Vector (Vector Nat 7) 3

def views (pool : Nat) : PoolSet := Vector.ofFn fun s =>
  Vector.ofFn fun k => allowed bank[k.val] (localPool pool s)

private def tables : Vector PoolSet 243 := Vector.ofFn fun v =>
  views (PackedAdj.adj (⟨243+v.val,by have := v.isLt; omega⟩ : Word))

def allowedFrom (src : Word) (dst : Digit) (k : K) := tables[src.val%243][dst.val][k.val]

theorem view_hit {pool : Nat} {s : Digit} {k : K} (i : Nat) (hi : i < (FourCatalogue.vertices k.val).size)
    (live : ∀ v ∈ (FourCatalogue.vertices k.val)[i], BitSearch.Has pool (makeWord s v)) :
    ((views pool)[s.val][k.val]).testBit i = true := by
  simp only [views,Vector.getElem_ofFn]
  apply allowed_hit _ _ i (by simpa [bank,CatalogueData.buildCatalog] using hi)
  intro v hv
  exact local_hit (live v (by simpa [bank,CatalogueData.buildCatalog] using hv))

theorem accept_hit (g s : Digit) (u : Mid) (k : K) (i : Nat) (hi : i < (FourCatalogue.vertices k.val).size)
    (live : ∀ v ∈ (FourCatalogue.vertices k.val)[i], Compatible (makeWord g u) (makeWord s v)) :
    (allowedFrom (makeWord g u) s k).testBit i = true := by
  have orig : (⟨243+(makeWord g u).val%243,by have := (makeWord g u).isLt; omega⟩ : Word) = makeWord g u := by
    apply Fin.ext
    simp only [makeWord,Fin.val_mk]
    have := g.isLt
    have := u.isLt
    omega
  simp only [allowedFrom,tables,Vector.getElem_ofFn,orig]
  exact view_hit i hi fun v hv => PackedAdj.Native.sound (live v hv)

end EditCode.Row12
