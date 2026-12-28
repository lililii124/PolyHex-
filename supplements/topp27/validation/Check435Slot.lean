import TilePack

namespace PolyHex.TileCert
example (ts : List Block) (i : Fin ts.length) : (slot ts i).val = ts.get i := rfl
#print axioms slot
#print axioms slot_onto
end PolyHex.TileCert
