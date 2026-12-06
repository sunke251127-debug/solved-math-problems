import EditCode.MatrixJobs
import EditCode.FourCatalogue
import EditCode.PackedAdj

open EditCode

namespace GpuExport

private def field (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  (String.ofList (List.replicate (16-ds.length) '0' ++ ds)).toLower

private def entries (m : Matrix3) : List String :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => toString (m i j)

def writeJobs (path : System.FilePath) : IO Unit :=
  IO.FS.withFile path .write fun h => do
    h.putStrLn "TERNARY_EDIT_JOBS 1"
    h.putStrLn "WORDS 729"
    for w in List.finRange 729 do
      let row := PackedAdj.adj w
      let blocks := (List.range 12).map fun k => field ((row >>> (64*k)) % (2^64))
      h.putStrLn (String.intercalate " " (["A",toString w.val] ++ blocks))
    let jobs := MatrixJobs.jobs
    h.putStrLn s!"JOBS {jobs.length}"
    for (j,i) in jobs.zipIdx do
      let fields := match j with
        | .profile p => ["P"] ++ entries p.matrix
        | .anchor w => ["A", toString w.val] ++ entries MatrixShard.uniform
      h.putStrLn (String.intercalate " " (["J",toString i] ++ fields))

def writeCatalogue (path : System.FilePath) : IO Unit :=
  IO.FS.withFile path .write fun h => do
    h.putStrLn "TERNARY_EDIT_CATALOGUE 1"
    h.putStrLn "SIZES 8"
    for k in List.range 8 do
      let rows := FourCatalogue.vertices k
      h.putStrLn s!"K {k} {rows.size}"
      for (clique,i) in rows.toList.zipIdx do
        h.putStrLn (String.intercalate " " (["C",toString k,toString i] ++
          clique.map (fun v => toString v.val)))

end GpuExport

def main (args : List String) : IO Unit := do
  match args with
  | [jobs,catalogue] => GpuExport.writeJobs jobs; GpuExport.writeCatalogue catalogue
  | _ => throw (IO.userError "usage: ExportJobs.lean JOBS_FILE CATALOGUE_FILE")
