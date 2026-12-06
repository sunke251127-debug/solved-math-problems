import EditCode.GPUBalanced
import MatrixReplay.J000
import MatrixReplay.J001
import MatrixReplay.J002
import MatrixReplay.J003
import MatrixReplay.J004
import MatrixReplay.J005
import MatrixReplay.J006
import MatrixReplay.J007
import MatrixReplay.J008
import MatrixReplay.J009
import MatrixReplay.J010
import MatrixReplay.J011
import GPUReplay.J012
import GPUReplay.J013
import GPUReplay.J014
import GPUReplay.J015
import GPUReplay.J016
import GPUReplay.J017
import GPUReplay.J018
import GPUReplay.J019
import GPUReplay.J020
import GPUReplay.J021
import GPUReplay.J022
import GPUReplay.J023
import GPUReplay.J024
import GPUReplay.J025
import GPUReplay.J026
import GPUReplay.J027
import GPUReplay.J028
import GPUReplay.J029
import GPUReplay.J030
import GPUReplay.J031
import GPUReplay.J032
import GPUReplay.J033
import GPUReplay.J034
import GPUReplay.J035
import GPUReplay.J036
import GPUReplay.J037
import GPUReplay.J038
import GPUReplay.J039
import GPUReplay.J040
import GPUReplay.J041
import GPUReplay.J042
import GPUReplay.J043
import GPUReplay.J044
import GPUReplay.J045
import GPUReplay.J046
import GPUReplay.J047
import GPUReplay.J048
import GPUReplay.J049
import GPUReplay.J050
import GPUReplay.J051
import GPUReplay.J052
import GPUReplay.J053
import GPUReplay.J054
import MatrixReplay.J055
import GPUReplay.J056
import GPUReplay.J057
import GPUReplay.J058
import GPUReplay.J059
import GPUReplay.J060
import GPUReplay.J061
import GPUReplay.J062
import GPUReplay.J063
import GPUReplay.J064
import GPUReplay.J065
import GPUReplay.J066
import GPUReplay.J067
import GPUReplay.J068
import GPUReplay.J069
import GPUReplay.J070
import GPUReplay.J071
import GPUReplay.J072
import GPUReplay.J073
import GPUReplay.J074
import GPUReplay.J075
import GPUReplay.J076
import GPUReplay.J077
import GPUReplay.J078
import GPUReplay.J079
import GPUReplay.J080
import GPUReplay.J081
import GPUReplay.J082
import GPUReplay.J083
import GPUReplay.J084
import GPUReplay.J085
import GPUReplay.J086
import GPUReplay.J087
import GPUReplay.J088
import GPUReplay.J089
import GPUReplay.J090
import GPUReplay.J091
import GPUReplay.J092
import GPUReplay.J093
import GPUReplay.J094
import GPUReplay.J095
import GPUReplay.J096
import GPUReplay.J097
import GPUReplay.J098
import GPUReplay.J099
import GPUReplay.J100
import GPUReplay.J101
import GPUReplay.J102
import GPUReplay.J103
import GPUReplay.J104
import GPUReplay.J105
import GPUReplay.J106
import GPUReplay.J107
import GPUReplay.J108
import GPUReplay.J109
import GPUReplay.J110
import GPUReplay.J111
import GPUReplay.J112
import GPUReplay.J113
import GPUReplay.J114
import GPUReplay.J115
import GPUReplay.J116
import GPUReplay.J117
import GPUReplay.J118
import GPUReplay.J119
import GPUReplay.J120
import CatalogueReplay.J121
import CatalogueReplay.J122

namespace MatrixReplay
open EditCode.MatrixJobs
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def certificates : List { i : Nat // EditCode.GPU.ResolvedAt i } := [
  ⟨0, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J000)⟩,
  ⟨1, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J001)⟩,
  ⟨2, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J002)⟩,
  ⟨3, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J003)⟩,
  ⟨4, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J004)⟩,
  ⟨5, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J005)⟩,
  ⟨6, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J006)⟩,
  ⟨7, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J007)⟩,
  ⟨8, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J008)⟩,
  ⟨9, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J009)⟩,
  ⟨10, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J010)⟩,
  ⟨11, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J011)⟩,
  ⟨12, GPUReplay.J012⟩,
  ⟨13, GPUReplay.J013⟩,
  ⟨14, GPUReplay.J014⟩,
  ⟨15, GPUReplay.J015⟩,
  ⟨16, GPUReplay.J016⟩,
  ⟨17, GPUReplay.J017⟩,
  ⟨18, GPUReplay.J018⟩,
  ⟨19, GPUReplay.J019⟩,
  ⟨20, GPUReplay.J020⟩,
  ⟨21, GPUReplay.J021⟩,
  ⟨22, GPUReplay.J022⟩,
  ⟨23, GPUReplay.J023⟩,
  ⟨24, GPUReplay.J024⟩,
  ⟨25, GPUReplay.J025⟩,
  ⟨26, GPUReplay.J026⟩,
  ⟨27, GPUReplay.J027⟩,
  ⟨28, GPUReplay.J028⟩,
  ⟨29, GPUReplay.J029⟩,
  ⟨30, GPUReplay.J030⟩,
  ⟨31, GPUReplay.J031⟩,
  ⟨32, GPUReplay.J032⟩,
  ⟨33, GPUReplay.J033⟩,
  ⟨34, GPUReplay.J034⟩,
  ⟨35, GPUReplay.J035⟩,
  ⟨36, GPUReplay.J036⟩,
  ⟨37, GPUReplay.J037⟩,
  ⟨38, GPUReplay.J038⟩,
  ⟨39, GPUReplay.J039⟩,
  ⟨40, GPUReplay.J040⟩,
  ⟨41, GPUReplay.J041⟩,
  ⟨42, GPUReplay.J042⟩,
  ⟨43, GPUReplay.J043⟩,
  ⟨44, GPUReplay.J044⟩,
  ⟨45, GPUReplay.J045⟩,
  ⟨46, GPUReplay.J046⟩,
  ⟨47, GPUReplay.J047⟩,
  ⟨48, GPUReplay.J048⟩,
  ⟨49, GPUReplay.J049⟩,
  ⟨50, GPUReplay.J050⟩,
  ⟨51, GPUReplay.J051⟩,
  ⟨52, GPUReplay.J052⟩,
  ⟨53, GPUReplay.J053⟩,
  ⟨54, GPUReplay.J054⟩,
  ⟨55, EditCode.GPU.from_original (resolvedAt_of_check MatrixReplay.J055)⟩,
  ⟨56, GPUReplay.J056⟩,
  ⟨57, GPUReplay.J057⟩,
  ⟨58, GPUReplay.J058⟩,
  ⟨59, GPUReplay.J059⟩,
  ⟨60, GPUReplay.J060⟩,
  ⟨61, GPUReplay.J061⟩,
  ⟨62, GPUReplay.J062⟩,
  ⟨63, GPUReplay.J063⟩,
  ⟨64, GPUReplay.J064⟩,
  ⟨65, GPUReplay.J065⟩,
  ⟨66, GPUReplay.J066⟩,
  ⟨67, GPUReplay.J067⟩,
  ⟨68, GPUReplay.J068⟩,
  ⟨69, GPUReplay.J069⟩,
  ⟨70, GPUReplay.J070⟩,
  ⟨71, GPUReplay.J071⟩,
  ⟨72, GPUReplay.J072⟩,
  ⟨73, GPUReplay.J073⟩,
  ⟨74, GPUReplay.J074⟩,
  ⟨75, GPUReplay.J075⟩,
  ⟨76, GPUReplay.J076⟩,
  ⟨77, GPUReplay.J077⟩,
  ⟨78, GPUReplay.J078⟩,
  ⟨79, GPUReplay.J079⟩,
  ⟨80, GPUReplay.J080⟩,
  ⟨81, GPUReplay.J081⟩,
  ⟨82, GPUReplay.J082⟩,
  ⟨83, GPUReplay.J083⟩,
  ⟨84, GPUReplay.J084⟩,
  ⟨85, GPUReplay.J085⟩,
  ⟨86, GPUReplay.J086⟩,
  ⟨87, GPUReplay.J087⟩,
  ⟨88, GPUReplay.J088⟩,
  ⟨89, GPUReplay.J089⟩,
  ⟨90, GPUReplay.J090⟩,
  ⟨91, GPUReplay.J091⟩,
  ⟨92, GPUReplay.J092⟩,
  ⟨93, GPUReplay.J093⟩,
  ⟨94, GPUReplay.J094⟩,
  ⟨95, GPUReplay.J095⟩,
  ⟨96, GPUReplay.J096⟩,
  ⟨97, GPUReplay.J097⟩,
  ⟨98, GPUReplay.J098⟩,
  ⟨99, GPUReplay.J099⟩,
  ⟨100, GPUReplay.J100⟩,
  ⟨101, GPUReplay.J101⟩,
  ⟨102, GPUReplay.J102⟩,
  ⟨103, GPUReplay.J103⟩,
  ⟨104, GPUReplay.J104⟩,
  ⟨105, GPUReplay.J105⟩,
  ⟨106, GPUReplay.J106⟩,
  ⟨107, GPUReplay.J107⟩,
  ⟨108, GPUReplay.J108⟩,
  ⟨109, GPUReplay.J109⟩,
  ⟨110, GPUReplay.J110⟩,
  ⟨111, GPUReplay.J111⟩,
  ⟨112, GPUReplay.J112⟩,
  ⟨113, GPUReplay.J113⟩,
  ⟨114, GPUReplay.J114⟩,
  ⟨115, GPUReplay.J115⟩,
  ⟨116, GPUReplay.J116⟩,
  ⟨117, GPUReplay.J117⟩,
  ⟨118, GPUReplay.J118⟩,
  ⟨119, GPUReplay.J119⟩,
  ⟨120, GPUReplay.J120⟩,
  ⟨121, EditCode.GPU.from_original CatalogueReplay.J121⟩,
  ⟨122, EditCode.GPU.from_original CatalogueReplay.J122⟩]

theorem resolved : ∀ i ∈ List.range jobs.length, EditCode.GPU.ResolvedAt i := by
  intro i hi
  have ids : certificates.map Subtype.val = List.range 123 := by rfl
  rw [length_jobs, ← ids] at hi
  obtain ⟨certificate, _, eq⟩ := List.mem_map.mp hi
  exact eq ▸ certificate.property

/-- A code cannot have twelve words in each first-symbol section and each
    last-symbol section. Such margins would give thirty-six words in total. -/
theorem noBalanced36 (xs : List EditCode.Word) (valid : EditCode.ValidCode xs) :
    ¬ EditCode.Balanced (EditCode.endMatrix xs) :=
  EditCode.GPU.balanced_impossible_of_resolved resolved xs valid

end MatrixReplay
