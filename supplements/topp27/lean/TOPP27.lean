import CloseTrace

/-!
# TOPP Problem 27 within the prescribed PolyHex geometry

The proof constructs a boundary colouring. No hypothesis is imposed
on the number of boundary components or on a comparison triangulation.
-/
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads Topp

variable {K : Set X} {B : Finset Tuple}

theorem alternates_of_simply_connected
    (d : Domain K) (s : Surface K B) (sc : SimplyConnectedSpace (↥K)) :
    ∃ c : X → F2, Alternates B c := by
  obtain ⟨_,Q,h⟩ := s.grid
  obtain ⟨_,r,_⟩ := fixed_boundary d Q (fun _ => false)
  obtain ⟨c,hc⟩ := gridColor r d sc
  refine ⟨c,?_⟩
  intro v hv
  obtain ⟨i,rfl⟩ := (h v).mp hv
  exact hc i

theorem all_boundary_cycles_even
    (d : Domain K) (s : Surface K B) (sc : SimplyConnectedSpace (↥K))
    (E : Finset (Set X)) (he : ∀ e ∈ E, Edge B e)
    (hc : Unordered.EvenDegrees E) : E.card % 2 = 0 := by
  obtain ⟨_,h⟩ := alternates_of_simply_connected d s sc
  exact parity_of_alternates h E he hc

theorem boundary_parity_of_simply_connected
    (d : Domain K) (s : Surface K B) (sc : SimplyConnectedSpace (↥K))
    (E : Finset (Set X)) (he : ∀ e ∈ E, Edge B e)
    (hc : Unordered.EvenDegrees E)
    (_hb : Unordered.Bounds K E) : E.card % 2 = 0 :=
  all_boundary_cycles_even d s sc E he hc

theorem cycles_iff_even_of_simply_connected
    (d : Domain K) (s : Surface K B) (sc : SimplyConnectedSpace (↥K)) :
    Cycles K B ↔ B.card % 2 = 0 :=
  ⟨fun h => h.1,fun even => ⟨even,boundary_parity_of_simply_connected d s sc⟩⟩

theorem topp27
    (d : Domain K) (s : Surface K B) (sc : SimplyConnectedSpace (↥K)) :
    (∃ C : Finset (Set X), Mesh K B C) ↔ B.card % 2 = 0 := by
  obtain ⟨_,Q,_⟩ := s.grid
  exact (exists_iff ((domain_iff Q).mp d) s).trans (cycles_iff_even_of_simply_connected d s sc)

theorem topp27_sufficiency
    (d : Domain K) (s : Surface K B) (sc : SimplyConnectedSpace (↥K))
    (even : B.card % 2 = 0) : ∃ C : Finset (Set X), Mesh K B C :=
  (topp27 d s sc).mpr even

theorem topp27_simultaneous
    (d : Domain K) (s : Surface K B) (sc : SimplyConnectedSpace (↥K)) :
    (∃ C, Mesh K B C ∧ (RationalSurface B → RationalMesh C) ∧
      ∀ δ T, Triangulation K B δ T → C.card ≤ 385568 * T.card) ↔ B.card % 2 = 0 := by
  obtain ⟨_,Q,_⟩ := s.grid
  exact (simultaneous ((domain_iff Q).mp d) s).trans (cycles_iff_even_of_simply_connected d s sc)

#print axioms alternates_of_simply_connected
#print axioms all_boundary_cycles_even
#print axioms boundary_parity_of_simply_connected
#print axioms cycles_iff_even_of_simply_connected
#print axioms topp27
#print axioms topp27_sufficiency
#print axioms topp27_simultaneous
end PolyHex.Prescribed.Unnumbered
