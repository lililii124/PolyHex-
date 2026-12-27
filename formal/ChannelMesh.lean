import PlacedChannels
import SharedCap

/-!
# A face-to-face mesh of the union of all passage solids

This mesh occupies a closed subset of the domain. It carries every
prescribed boundary quadrangle. The closed residual sets in the
parents cover everything still missing.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained.RouteMarks.Openings
variable {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)
namespace Channels
variable {O} {b : Fin F → Bool} (N : O.Channels b)

abbrev Index := Σ u, Fin (N.batch u).size

def solid (i : N.Index) : SolidHex := (N.batch i.1).hex i.2

def support : Set X := ⋃ u, (N.batch u).support

theorem support_iff (x : X) : x ∈ N.support ↔ ∃ i, x ∈ (N.solid i).cell.body := by
  rw [support,mem_iUnion]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨i,hi⟩ := ((N.batch u).support_iff x).mp h
    exact ⟨⟨u,i⟩,hi⟩
  · rintro ⟨⟨u,i⟩,h⟩
    exact ⟨u,(N.batch u).cell_sub i h⟩

theorem inside (i : N.Index) : (N.solid i).cell.body ⊆ p.piece R.split i.1 :=
  (N.batch i.1).inside i.2

theorem subset : N.support ⊆ K :=
  iUnion_subset (fun u => (N.batch u).support_sub.trans (p.piece_in R.split u))

theorem compact : IsCompact N.support :=
  isCompact_iUnion fun u => (N.batch u).support_compact

theorem cover : K = N.support ∪ ⋃ u, (N.batch u).rest := by
  apply Subset.antisymm _ (union_subset N.subset
    (iUnion_subset (fun u => (N.batch u).rest_sub.trans (p.piece_in R.split u))))
  intro x hx
  obtain ⟨u,hu⟩ := (p.piece_cover R.split x).mp hx
  rcases (N.batch u).rest_cover.subset hu with hr|hs
  · exact Or.inr (mem_iUnion.mpr ⟨u,hr⟩)
  · exact Or.inl (mem_iUnion.mpr ⟨u,hs⟩)

theorem distinct : Function.Injective (fun i => (N.solid i).cell.body) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ eq
  change ((N.batch u).hex i).cell.body = ((N.batch v).hex j).cell.body at eq
  obtain ⟨x,hx⟩ := ((N.batch u).hex i).full
  have hit := (N.batch v).inside j (eq.subset (interior_subset hx))
  obtain rfl := p.piece_private R.split u x (interior_mono ((N.batch u).inside i) hx) v hit
  obtain rfl := (N.batch v).distinct eq
  rfl

theorem meet (i j : N.Index) :
    IsExtreme ℝ (N.solid i).cell.body ((N.solid i).cell.body ∩ (N.solid j).cell.body) := by
  rcases i with ⟨u,i⟩
  rcases j with ⟨v,j⟩
  by_cases e : u = v
  · subst v
    exact (N.batch u).meet i j
  · exact O.cross_meet ((N.batch u).contact i) ((N.batch v).contact j)
      ((N.batch u).inside i) ((N.batch v).inside j) e

def mesh : Mesh N.support N.Index where
  cell i := (N.solid i).cell
  cover := N.support_iff
  meet := N.meet

theorem regular : FacetGeometry.Regular N.mesh := ⟨fun i => (N.solid i).full,N.distinct⟩

theorem base (f : Fin F) : ∃ i, Facet (N.solid i).cell.body (Q.quad f).body := by
  obtain ⟨i,fac⟩ := (N.batch (R.owner (R.leaf f))).base f rfl
  exact ⟨⟨_,i⟩,fac⟩

theorem skin : frontier K ⊆ N.support := by
  intro x hx
  obtain ⟨f,hf⟩ := (Q.skin x).mp hx
  obtain ⟨i,fac⟩ := N.base f
  exact (N.support_iff x).mpr ⟨i,fac.1.2.2.2.1 hf⟩

theorem trace (i : N.Index) :
    (N.solid i).cell.body ∩ frontier K = ∅ ∨
    ∃ f, R.owner (R.leaf f) = i.1 ∧
      (N.solid i).cell.body ∩ frontier K = (Q.quad f).body ∧
      Facet (N.solid i).cell.body (Q.quad f).body :=
  O.contact_skin ((N.batch i.1).contact i.2) (N.inside i)

theorem exact_skin (S : Set X) :
    ((∃ i, Facet (N.solid i).cell.body S) ∧ S ⊆ frontier K) ↔
    ∃ f, S = (Q.quad f).body := by
  constructor
  · rintro ⟨⟨i,h⟩,sub⟩
    have both := subset_inter h.1.2.2.2.1 sub
    rcases N.trace i with eq|⟨f,_,eq,fac⟩
    · obtain ⟨x,hx⟩ := h.1.1
      exact (eq.subset (both hx)).elim
    · exact ⟨f,h.2 _ fac.1 (both.trans eq.subset)⟩
  · rintro ⟨f,rfl⟩
    exact ⟨N.base f,fun x hx => (Q.skin x).mpr ⟨f,hx⟩⟩

theorem paired_window {u v W} (a : O.Window u v W) :
    ∃ i j : N.Index, i.1 = u ∧ j.1 = v ∧ i ≠ j ∧
      Facet (N.solid i).cell.body W ∧ Facet (N.solid j).cell.body W ∧
      (N.solid i).cell.body ∩ (N.solid j).cell.body = W := by
  obtain ⟨i,fi⟩ := (N.batch u).window a
  obtain ⟨j,fj⟩ := (N.batch v).window (O.window_symm a)
  have ne := R.step_ne (O.window_step a)
  refine ⟨⟨u,i⟩,⟨v,j⟩,rfl,rfl,fun e => ne (congrArg Sigma.fst e),fi,fj,?_⟩
  obtain ⟨x,hx⟩ := O.window_nonempty a
  have hi := fi.1.2.2.2.1 hx
  have hj := fj.1.2.2.2.1 hx
  rcases O.classify ((N.batch u).contact i) ((N.batch u).inside i) ne hi
      ((N.batch v).inside j hj) with ⟨f,_,hf,_⟩|⟨V,w,_,_,eq⟩
  · exact (disjoint_left.mp (O.window_skin a) hx ((Q.skin x).mpr ⟨f,hf⟩)).elim
  · rw [O.window_unique w a] at eq
    exact Subset.antisymm (fun _ h => eq.subset ⟨h.1,(N.batch v).inside j h.2⟩)
      (subset_inter fi.1.2.2.2.1 fj.1.2.2.2.1)

theorem open_passage {u v W} (a : O.Window u v W) :
    Assembly.relativeInterior W ⊆ interior N.support := by
  obtain ⟨i,j,_,_,ne,fi,fj,_⟩ := N.paired_window a
  obtain ⟨f,eq⟩ := ((N.solid i).listed W).mp fi
  rw [← eq] at fi fj ⊢
  exact FacetGeometry.shared_relative (g := (N.solid i).face f) (i:=i) (j:=j)
    N.regular fi.1.2.2.2.1 fj.1.2.2.2.1 ne

#print axioms support_iff
#print axioms inside
#print axioms subset
#print axioms compact
#print axioms cover
#print axioms distinct
#print axioms meet
#print axioms mesh
#print axioms regular
#print axioms base
#print axioms skin
#print axioms trace
#print axioms exact_skin
#print axioms paired_window
#print axioms open_passage

end Channels
end Retained.RouteMarks.Openings
end PolyHex.Prescribed.Peaks
