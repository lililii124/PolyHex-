import MirrorTetPair

/-!
# Filling a tetrahedron with normalized face weights

One singleton weight is common to the pair of faces on ij.
Each of the faces on uv has its own singleton weight. All four
templates have equal endpoint weights in the reference chart.
The chart itself has four independent positive vertex weights.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection
noncomputable section

variable {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k)

theorem standard_faces (b : Bool) (l : Fin 3) (a : pieces l) :
    ∃ k r, display (top hs) b l a = ((sourceNet hs k).g r).body := by
  fin_cases l
  · cases b
    · exact ⟨0,a,display_zero hs a⟩
    · exact ⟨1,a,display_one hs a⟩
  · exact ⟨2,⟨b,a⟩,display_two hs b a⟩
  · exact ⟨3,⟨b,a⟩,display_three hs b a⟩

theorem standard_cover (k : Fin 4) (r : WeightedTriangle.Index) :
    ∃ b l a, display (top hs) b l a = ((sourceNet hs k).g r).body := by
  fin_cases k
  · exact ⟨false,0,r,display_zero hs r⟩
  · exact ⟨true,0,r,display_one hs r⟩
  · exact ⟨r.1,1,r.2,display_two hs r.1 r.2⟩
  · exact ⟨r.1,2,r.2,display_three hs r.1 r.2⟩

variable (p : Fin 4 → X) (hp : AffineIndependent ℝ p)
  (w : Fin 4 → ℝ) (hw : ∀ k, 0 < w k)

def realize : HexFilling (Tet p) (Fin 86) :=
  fill86 (top hs) (cuts s) (cuts_inside hs) (top_side hs) (top_trace hs) total p hp w hw

theorem realize_facet (k : Fin 4) (r : WeightedTriangle.Index) :
    (realize hs p hp w hw).HasFacet
      (Projection.F (chart p hp w hw).toLinearMap '' ((sourceNet hs k).g r).body) := by
  obtain ⟨b,l,a,h⟩ := standard_cover hs k r
  rw [← h]
  exact fill86_facet (top hs) (cuts s) (cuts_inside hs) (top_side hs) (top_trace hs) total
    p hp w hw b l a

theorem realize_exact (S : Set X) :
    ((realize hs p hp w hw).HasFacet S ∧ S ⊆ frontier (Tet p)) ↔
      ∃ k r, S = Projection.F (chart p hp w hw).toLinearMap '' ((sourceNet hs k).g r).body := by
  refine (fill86_exact (top hs) (cuts s) (cuts_inside hs) (top_side hs) (top_trace hs) total
    p hp w hw S).trans ?_
  constructor
  · rintro ⟨b,l,a,rfl⟩
    obtain ⟨k,r,h⟩ := standard_faces hs b l a
    exact ⟨k,r,congrArg (fun E => Projection.F (chart p hp w hw).toLinearMap '' E) h⟩
  · rintro ⟨k,r,rfl⟩
    obtain ⟨b,l,a,h⟩ := standard_cover hs k r
    exact ⟨b,l,a,congrArg (fun E => Projection.F (chart p hp w hw).toLinearMap '' E) h.symm⟩

theorem realize_rational (rs : Rational.Coords s)
    (rp : ∀ k, RationalPoint (p k)) (rw : Rational.Coords w) :
    (realize hs p hp w hw).Rational :=
  fill86_rational (top hs) (cuts s) (cuts_inside hs) (top_side hs) (top_trace hs) total
    p hp w hw (top_rat hs rs) rp rw

#print axioms standard_faces
#print axioms standard_cover
#print axioms realize
#print axioms realize_facet
#print axioms realize_exact
#print axioms realize_rational

end
end PolyHex.MirrorTet
