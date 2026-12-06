import EditCode.MatrixJobProofs

namespace CatalogueReplay

theorem J121 : EditCode.MatrixJobs.ResolvedAt 121 :=
  EditCode.MatrixJobs.resolvedAt_of_catalog (by native_decide)

end CatalogueReplay
