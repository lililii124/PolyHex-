import FacetMultiplicity
import FacetPairs
import QuadWedge

/-!
# Geometric facet labels

Given six geometric quadrilaterals per cell and one extreme occurrence
for each prescribed boundary polygon, deduce all interior pairs.
-/
namespace PolyHex.FacetGeometry
open Set Cubical Prescribed Pairing QuadWedge
variable {K : Set X} {H F q : ℕ} {Q : Grid K F q}
variable {m : Mesh K (Fin H)} {s : Place H → Quad}

structure Labels (m : Mesh K (Fin H)) (s : Place H → Quad) : Prop where
  distinct : ∀ i, Function.Injective (fun k => (s (i,k)).body)
  listed : ∀ i S, Facet (m.cell i).body S ↔ ∃ k, (s (i,k)).body = S

def Caps (m : Mesh K (Fin H)) (Q : Grid K F q) :=
  ∀ f, ∃ i, IsExtreme ℝ (m.cell i).body (Q.quad f).body

variable (r : Regular m) (t : Labels m s) (b : Caps m Q)

theorem Labels.facet (t : Labels m s) (p : Place H) :
    Facet (m.cell p.1).body (s p).body :=
  (t.listed _ _).mpr ⟨p.2,rfl⟩

theorem Labels.place (t : Labels m s) {p q : Place H} (same : p.1 = q.1)
    (eq : (s p).body = (s q).body) : p = q := by
  obtain ⟨i,u⟩ := p
  obtain ⟨j,v⟩ := q
  change i = j at same
  subst j
  exact Prod.ext rfl (t.distinct _ eq)

include t in
theorem name_of_proper {i} {g : Quad} (u : ProperFace (m.cell i).body g.body) :
    ∃ k, (s (i,k)).body = g.body := by
  obtain ⟨S,f,sub⟩ := larger_facet _ u
  obtain ⟨k,hk⟩ := (t.listed _ _).mp f
  subst S
  exact ⟨k,(Quad.rigid (u.2.2.2.mono f.1.2.2.2.1 sub)).symm⟩

include r t b in
theorem cap_name (f : Fin F) : ∃ p, (s p).body = (Q.quad f).body := by
  obtain ⟨i,ex⟩ := b f
  have proper : (Q.quad f).body ≠ (m.cell i).body := by
    intro h
    obtain ⟨x,hx⟩ := r.full i
    have hz := (Q.skin x).mpr ⟨f,h.symm ▸ interior_subset hx⟩
    exact hz.2 (interior_mono (m.subset i) hx)
  obtain ⟨k,hk⟩ := name_of_proper t (i:=i) (g:=Q.quad f)
    ⟨⟨_,((Q.quad f).corners 0).1⟩,proper,(Q.quad f).convex,ex⟩
  exact ⟨(i,k),hk⟩

include b in
theorem boundary_name {g : Quad} {i} (u : Facet (m.cell i).body g.body)
    {z} (d₀ : z ∈ openSegment ℝ (g.v 0) (g.v 2)) (d₁ : z ∈ openSegment ℝ (g.v 1) (g.v 3))
    (bd : z ∈ frontier K) : ∃ f, g.body = (Q.quad f).body := by
  obtain ⟨f,hf⟩ := (Q.skin _).mp bd
  obtain ⟨j,ex⟩ := b f
  have a := center_hit (m:=m) u d₀ d₁ (j:=j) (ex.1 hf)
  have gz := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 d₀
  have e : IsExtreme ℝ g.body (g.body ∩ (Q.quad f).body) :=
    ((m.transfer u.1.2.2.2 a).inter ex).mono a inter_subset_left
  have sub := (g.center_forces e (g.convex.inter (Q.quad f).convex) ⟨gz,hf⟩ d₀ d₁).trans
    inter_subset_right
  exact ⟨f,Quad.rigid ((m.transfer u.1.2.2.2 a).mono ex.1 sub)⟩

include r t b in
theorem geometric_pairs : Mates Q s := by
  constructor
  · intro f
    obtain ⟨p,hp⟩ := cap_name r t b f
    refine ⟨p,hp,?_⟩
    intro q hq
    have eq := hq.trans hp.symm
    apply t.place _ eq
    by_contra ne
    obtain ⟨z,hz⟩ := (Q.quad f).diagonals
    obtain ⟨L,nz,_,pos,neg⟩ := wedge (Q.quad f) z hz.1 hz.2
    have gz := (Q.quad f).convex.openSegment_subset ((Q.quad f).corners 0).1
      ((Q.quad f).corners 2).1 hz.1
    have inside := shared_inside r nz pos neg gz
      (hq.symm.subset.trans (t.facet q).1.2.2.2.1)
      (hp.symm.subset.trans (t.facet p).1.2.2.2.1) ne
    exact ((Q.skin _).mpr ⟨f,gz⟩).2 inside
  · intro p missing
    obtain ⟨z,d₀,d₁⟩ := (s p).diagonals
    have gz := (s p).convex.openSegment_subset ((s p).corners 0).1
      ((s p).corners 2).1 d₀
    have u := t.facet p
    have a := u.1.2.2.2.1
    have inside : z ∈ interior K := by
      by_contra h
      have bd : z ∈ frontier K := ⟨subset_closure (m.subset _ (a gz)),h⟩
      obtain ⟨f,hf⟩ := boundary_name b u d₀ d₁ bd
      exact missing f hf
    obtain ⟨j,neq,hj⟩ := second_cell (m:=m) u.1 gz inside
    have sub := center_hit (m:=m) u d₀ d₁ hj
    obtain ⟨k,hk⟩ := name_of_proper t (proper_hit r u sub)
    refine ⟨(j,k),⟨fun e => neq (congrArg Prod.fst e),hk⟩,?_⟩
    rintro q ⟨different,he⟩
    obtain ⟨L,nz,_,pos,neg⟩ := wedge (s p) z d₀ d₁
    have no : p.1 ≠ q.1 := fun same => different (t.place same.symm he)
    have ij := neighbor_unique r nz pos neg gz a
      (he.symm.subset.trans (t.facet q).1.2.2.2.1) sub no neq.symm
    exact t.place ij (he.trans hk.symm)

#print axioms Labels.facet
#print axioms Labels.place
#print axioms name_of_proper
#print axioms cap_name
#print axioms boundary_name
#print axioms geometric_pairs

end PolyHex.FacetGeometry
