import LocalRest
import TileResult
import TileT0Fill
import TileT0Border
import TileT1Fill
import TileT1Border
import TileP0Fill
import TileP0Border
import TileP1Fill
import TileP1Border

/-!
# Four exact reference fillings

The retained cells and the boundary facets come from the same numbered
cover. Temporary cones appear only in the proofs of the equalities.
-/
namespace PolyHex
open Set Prescribed TileCert

theorem reference_tets : ReferenceTets := by
  constructor
  · rintro (_|_)
    · exact ⟨T0.filling⟩
    · exact ⟨T1.filling⟩
  · rintro (_|_)
    · exact ⟨P0.filling⟩
    · exact ⟨P1.filling⟩

#print axioms reference_tets
namespace TileCert

namespace T0
theorem skin_exact : filling.HasSkin (traces skin k) :=
  retain_skin positive full_mesh pairs full_eq temp_eq parent_eq exposed linked

#print axioms skin_exact
end T0

namespace T1
theorem skin_exact : filling.HasSkin (traces skin k) :=
  retain_skin positive full_mesh pairs full_eq temp_eq parent_eq exposed linked

#print axioms skin_exact
end T1

namespace P0
theorem skin_exact : filling.HasSkin (traces skin k) :=
  retain_skin positive full_mesh pairs full_eq temp_eq parent_eq exposed linked

#print axioms skin_exact
end P0

namespace P1
theorem skin_exact : filling.HasSkin (traces skin k) :=
  retain_skin positive full_mesh pairs full_eq temp_eq parent_eq exposed linked

#print axioms skin_exact
end P1

end TileCert
end PolyHex
