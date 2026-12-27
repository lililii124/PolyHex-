import FacetGeometry

/-!
# The two sides of a quadrilateral

An interior witness fixes a strict side. Distinct cells cannot take the
same side. Opposite sides fill a neighborhood of the diagonal crossing.
-/
namespace PolyHex.FacetGeometry
open Prescribed Cubical Set QuadWedge
variable {ι : Type} {K : Set X} {m : Mesh K ι}
variable {z : X} {g : Quad} {L : X →ₗ[ℝ] ℝ}

private theorem near_height {x : X} {p : X} (h : p ∈ openSegment ℝ z x)
    (pos : 0 < L (x-z)) : 0 < L (p-z) := by
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨t,ht,rfl⟩ := h
  rw [AffineMap.lineMap_apply_module',add_sub_cancel_right,map_smul,smul_eq_mul]
  exact mul_pos ht.1 pos

theorem off_plane {U : Set X} (o : IsOpen U) (ne : U.Nonempty)
    (nz : L ≠ 0) (z : X) : ∃ x ∈ U, L (x-z) ≠ 0 := by
  obtain ⟨a,ha⟩ := ne
  by_contra h
  have zero : ∀ x ∈ U, L (x-z) = 0 := fun x hx => by_contra fun u => h ⟨x,hx,u⟩
  apply nz
  apply LinearMap.ext
  intro y
  obtain ⟨p,hp,line⟩ := near_point o ha (y+a)
  rw [openSegment_eq_image_lineMap] at line
  obtain ⟨t,ht,rfl⟩ := line
  have eq := zero _ hp
  rw [AffineMap.lineMap_apply_module',add_sub_cancel_right,add_sub_assoc,map_add,
    map_smul,smul_eq_mul,zero a ha,add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left ht.1.ne'

def Takes (m : Mesh K ι) (z : X) (L : X →ₗ[ℝ] ℝ) (i : ι) :=
  ∃ x ∈ interior (m.cell i).body, 0 < L (x-z)

variable (r : Regular m)
include r

theorem takes_or {i : ι} (nz : L ≠ 0) :
    Takes m z L i ∨ Takes m z (-L) i := by
  obtain ⟨x,hx,ne⟩ := off_plane isOpen_interior (r.full i) nz z
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact Or.inr ⟨x,hx,neg_pos.mpr lt⟩
  · exact Or.inl ⟨x,hx,gt⟩

theorem one_side (side : Side g z L) (zg : z ∈ g.body)
    {i j} (a : g.body ⊆ (m.cell i).body) (b : g.body ⊆ (m.cell j).body)
    (u : Takes m z L i) (v : Takes m z L j) : i = j := by
  obtain ⟨x,hx,px⟩ := u
  obtain ⟨y,hy,py⟩ := v
  obtain ⟨U,o,hz,half⟩ := side (m.cell j).convex b (interior_subset hy) py
  obtain ⟨p,hp,line⟩ := near_point o hz x
  exact interior_private r ((m.cell i).convex.openSegment_self_interior_subset_interior
    (a zg) hx line) (half p hp (near_height line px).le)

omit r in
theorem opposite (left : Side g z L) (right : Side g z (-L))
    {i j} (a : g.body ⊆ (m.cell i).body) (b : g.body ⊆ (m.cell j).body)
    (u : Takes m z L i) (v : Takes m z (-L) j) : z ∈ interior K := by
  obtain ⟨x,hx,px⟩ := u
  obtain ⟨y,hy,py⟩ := v
  obtain ⟨U,o,hz,up⟩ := left (m.cell i).convex a (interior_subset hx) px
  obtain ⟨V,t,kz,down⟩ := right (m.cell j).convex b (interior_subset hy) py
  have sub : U ∩ V ⊆ K := by
    rintro p ⟨pU,pV⟩
    rcases le_total 0 (L (p-z)) with h|h
    · exact m.subset i (up p pU h)
    · exact m.subset j (down p pV (neg_nonneg.mpr h))
  exact interior_maximal sub (o.inter t) ⟨hz,kz⟩

theorem shared_inside (nz : L ≠ 0) (pos : Side g z L) (neg : Side g z (-L)) (zg : z ∈ g.body)
    {i j} (a : g.body ⊆ (m.cell i).body) (b : g.body ⊆ (m.cell j).body)
    (ne : i ≠ j) : z ∈ interior K := by
  rcases takes_or (z:=z) (i:=i) r nz with u|u <;> rcases takes_or (z:=z) (i:=j) r nz with v|v
  · exact (ne (one_side r pos zg a b u v)).elim
  · exact opposite pos neg a b u v
  · exact opposite pos neg b a v u
  · exact (ne (one_side r neg zg a b u v)).elim

theorem neighbor_unique (nz : L ≠ 0) (pos : Side g z L) (neg : Side g z (-L))
    (zg : z ∈ g.body) {i j k} (a : g.body ⊆ (m.cell i).body)
    (b : g.body ⊆ (m.cell j).body) (c : g.body ⊆ (m.cell k).body)
    (ij : i ≠ j) (ik : i ≠ k) : j = k := by
  rcases takes_or (z:=z) (i:=i) r nz with u|u
  · have v := (takes_or (z:=z) (i:=j) r nz).resolve_left
      (fun t => ij (one_side r pos zg a b u t))
    have w := (takes_or (z:=z) (i:=k) r nz).resolve_left
      (fun t => ik (one_side r pos zg a c u t))
    exact one_side r neg zg b c v w
  · have v := (takes_or (z:=z) (i:=j) r nz).resolve_right
      (fun t => ij (one_side r neg zg a b u t))
    have w := (takes_or (z:=z) (i:=k) r nz).resolve_right
      (fun t => ik (one_side r neg zg a c u t))
    exact one_side r pos zg b c v w

#print axioms off_plane
#print axioms takes_or
#print axioms one_side
#print axioms opposite
#print axioms shared_inside
#print axioms neighbor_unique

end PolyHex.FacetGeometry
