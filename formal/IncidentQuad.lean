import CleanGrid

namespace PolyHex.Prescribed
open Cubical Set
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

/-- A proper convex face of a prescribed quadrilateral containing a noncorner
    is one whole side. Opposite corners would force the crossing of both
    diagonals into the face and hence force the entire quadrilateral. -/
theorem Quad.proper_side (g : Quad) {E : Set X} (cv : Convex ℝ E)
    (ex : IsExtreme ℝ g.body E) (proper : ¬ g.body ⊆ E)
    {z : X} (hit : z ∈ E) (nov : ∀ k, g.v k ≠ z) :
    ∃ i, E = segment ℝ (g.v i) (g.v (i+1)) ∧ z ∈ openSegment ℝ (g.v i) (g.v (i+1)) := by
  have nodiag (i : Fin 4) (hi : g.v i ∈ E) (ho : g.v (i+2) ∈ E) : False := by
    obtain ⟨x,h₀,h₁⟩ := g.diagonals
    have h : x ∈ openSegment ℝ (g.v i) (g.v (i+2)) := by
      fin_cases i
      · exact h₀
      · exact h₁
      · rw [openSegment_symm]
        exact h₀
      · rw [openSegment_symm]
        exact h₁
    exact proper (g.center_forces ex cv (cv.openSegment_subset hi ho h) h₀ h₁)
  have gen := PyramidFaces.generated_by_vertices cv ex
  have hz : z ∈ convexHull ℝ (range g.v ∩ E) := by rw [← gen]; exact hit
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := convexHull_nonempty_iff.mp ⟨z,hz⟩
  have more : ¬ range g.v ∩ E ⊆ {g.v i} := by
    intro sub
    have h := convexHull_mono sub hz
    rw [convexHull_singleton] at h
    exact nov i (show z = g.v i from h).symm
  obtain ⟨_,⟨⟨j,rfl⟩,hj⟩,ne⟩ := Set.not_subset.mp more
  have ij : i ≠ j := by
    intro eq
    subst j
    exact ne rfl
  obtain ⟨k,hk,hn⟩ : ∃ k, g.v k ∈ E ∧ g.v (k+1) ∈ E := by
    rcases (by decide : ∀ i j : Fin 4, i ≠ j → j=i+2 ∨ j=i+1 ∨ i=j+1) i j ij with h|h|h
    · rw [h] at hj
      exact (nodiag i hi hj).elim
    · rw [h] at hj
      exact ⟨i,hi,hj⟩
    · rw [h] at hi
      exact ⟨j,hj,hi⟩
  have eq : E = segment ℝ (g.v k) (g.v (k+1)) := by
    refine Set.Subset.antisymm ?_ (cv.segment_subset hk hn)
    rw [gen, ← convexHull_pair]
    apply convexHull_mono
    rintro _ ⟨⟨l,rfl⟩,hl⟩
    rcases (by decide : ∀ k l : Fin 4, l=k ∨ l=k+1 ∨ l=k+2 ∨ l=k+1+2) k l with h|h|h|h <;>
      rw [h] at hl ⊢
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (nodiag k hk hl).elim
    · exact (nodiag _ hn hl).elim
  refine ⟨k,eq,?_⟩
  rw [eq, ← insert_endpoints_openSegment] at hit
  rcases hit with h|h|h
  · exact (nov _ h.symm).elim
  · exact (nov _ h.symm).elim
  · exact h

namespace Grid
variable (Q : Grid K F q)

theorem contact_side {f g : Fin F} (ne : f ≠ g) {z : X}
    (hf : z ∈ (Q.quad f).body) (hg : z ∈ (Q.quad g).body)
    (nov : ∀ k, (Q.quad f).v k ≠ z) :
    ∃ i, (Q.quad f).body ∩ (Q.quad g).body =
      segment ℝ ((Q.quad f).v i) ((Q.quad f).v (i+1)) ∧
      z ∈ openSegment ℝ ((Q.quad f).v i) ((Q.quad f).v (i+1)) := by
  refine (Q.quad f).proper_side ((Q.quad f).convex.inter (Q.quad g).convex)
    (Q.meet f g) ?_ ⟨hf,hg⟩ nov
  intro all
  have sub : (Q.quad f).body ⊆ (Q.quad g).body := fun _ hx => (all hx).2
  have rev := Q.meet g f
  rw [inter_eq_self_of_subset_right sub] at rev
  exact ne (Q.unique (Quad.rigid rev))

theorem face_edge_eq (f : Fin F) (k : Fin 4) :
    Q.edge (Q.face_edge f k) = segment ℝ ((Q.quad f).v k) ((Q.quad f).v (k+1)) := by
  unfold Grid.edge
  rcases Q.ends f k with eq|eq
  · rw [eq]
  · rw [eq,segment_symm]

theorem face_edge_open (f : Fin F) (k : Fin 4) :
    openSegment ℝ (Q.edges (Q.face_edge f k)).1 (Q.edges (Q.face_edge f k)).2 =
      openSegment ℝ ((Q.quad f).v k) ((Q.quad f).v (k+1)) := by
  rcases Q.ends f k with eq|eq
  · rw [eq]
  · rw [eq,openSegment_symm]

theorem pair_edge {f g : Fin F} (ne : f ≠ g) {z : X}
    (hf : z ∈ (Q.quad f).body) (hg : z ∈ (Q.quad g).body)
    (nov : ∀ h k, (Q.quad h).v k ≠ z) :
    ∃ i j, Q.face_edge f i = Q.face_edge g j ∧
      z ∈ openSegment ℝ (Q.edges (Q.face_edge f i)).1 (Q.edges (Q.face_edge f i)).2 := by
  obtain ⟨i,ei,hit⟩ := Q.contact_side ne hf hg (nov f)
  obtain ⟨j,ej,_⟩ := Q.contact_side ne.symm hg hf (nov g)
  refine ⟨i,j,Q.different ?_,?_⟩
  · change Q.edge (Q.face_edge f i) = Q.edge (Q.face_edge g j)
    rw [Q.face_edge_eq,Q.face_edge_eq,← ei,← ej,Set.inter_comm]
  · rw [Q.face_edge_open]
    exact hit

theorem edge_incident_iff {z : X} {e : Fin q}
    (op : z ∈ openSegment ℝ (Q.edges e).1 (Q.edges e).2)
    (nov : ∀ h k, (Q.quad h).v k ≠ z) (h : Fin F) :
    z ∈ (Q.quad h).body ↔ ∃ k, Q.face_edge h k = e := by
  have hit : z ∈ Q.edge e := openSegment_subset_segment ℝ _ _ op
  constructor
  · intro hh
    obtain ⟨f,g,_,iff⟩ := Q.twice e
    obtain ⟨i,hi⟩ := (iff f).mpr (Or.inl rfl)
    by_cases he : f = h
    · exact he ▸ ⟨i,hi⟩
    have hf : z ∈ (Q.quad f).body := by
      rw [← hi, Q.face_edge_eq] at hit
      exact ((Q.quad f).sides i).1 hit
    obtain ⟨a,b,eq,inside⟩ := Q.pair_edge he hf hh nov
    refine ⟨b,eq.symm.trans ?_⟩
    by_contra ne
    exact Set.disjoint_left.mp (Q.edge_open_disjoint ne) inside hit
  · rintro ⟨k,rfl⟩
    rw [Q.face_edge_eq] at hit
    exact ((Q.quad h).sides k).1 hit

end Grid

theorem Refined.incident_quads (t : Refined Q diag T) {v : X} (hv : v ∈ t.Extra) :
    (∃ f, ∀ g, v ∈ (Q.quad g).body ↔ g = f) ∨
    ∃ f g i j, f ≠ g ∧ Q.face_edge f i = Q.face_edge g j ∧
      v ∈ openSegment ℝ ((Q.quad f).v i) ((Q.quad f).v (i+1)) ∧
      ∀ h, v ∈ (Q.quad h).body ↔ h = f ∨ h = g := by
  obtain ⟨_,_,_,skin,nov⟩ := hv
  obtain ⟨f,hf⟩ := (Q.skin _).mp skin
  by_cases unique : ∀ h, v ∈ (Q.quad h).body → h = f
  · exact Or.inl ⟨f,fun h => ⟨unique h,fun eq => eq.symm ▸ hf⟩⟩
  push_neg at unique
  obtain ⟨g,hg,ne⟩ := unique
  obtain ⟨i,_,_,op⟩ := Q.pair_edge ne.symm hf hg nov
  obtain ⟨a,b,diff,inc⟩ := Q.twice (Q.face_edge f i)
  obtain ⟨k,hk⟩ := (inc a).mpr (Or.inl rfl)
  obtain ⟨l,hl⟩ := (inc b).mpr (Or.inr rfl)
  refine Or.inr ⟨a,b,k,l,diff,hk.trans hl.symm,?_,fun h =>
    (Q.edge_incident_iff op nov h).trans (inc h)⟩
  rw [← Q.face_edge_open,hk]
  exact op

#print axioms Quad.proper_side
#print axioms Grid.contact_side
#print axioms Grid.pair_edge
#print axioms Grid.edge_incident_iff
#print axioms Refined.incident_quads

/-- A noncorner on a diagonal belongs to just one parent quadrilateral. -/
theorem Grid.both_halves_owner (Q : Grid K F q) (diag : Fin F → Bool)
    {z : X} {f g : Fin F} (nov : ∀ k, (Q.quad f).v k ≠ z)
    (both : z ∈ Q.triangle diag (f,false) ∩ Q.triangle diag (f,true))
    (hg : z ∈ (Q.quad g).body) : f = g := by
  have hh := both.1
  have eq : Q.triangle diag (f,false) ∩ Q.triangle diag (f,true) =
      baseDiagonal (Q.quad f) (diag f) := halfQuad_inter _ _ false
  rw [eq] at both
  let i : Fin 4 := if diag f then 1 else 0
  change z ∈ segment ℝ ((Q.quad f).v i) ((Q.quad f).v (i+2)) at both
  rw [← insert_endpoints_openSegment] at both
  rcases both with h|h|op
  · exact (nov _ h.symm).elim
  · exact (nov _ h.symm).elim
  have hf : z ∈ (Q.quad f).body := halfQuad_subset _ _ _ hh
  obtain ⟨a,b⟩ := (Q.meet f g).2 ((Q.quad f).corners i).1
    ((Q.quad f).corners (i+2)).1 ⟨hf,hg⟩ op
  obtain ⟨x,u,v⟩ := (Q.quad f).diagonals
  have ox : x ∈ openSegment ℝ ((Q.quad f).v i) ((Q.quad f).v (i+2)) := by
    unfold i
    cases diag f
    · exact u
    · exact v
  have cv := (Q.quad f).convex.inter (Q.quad g).convex
  have all := (Q.quad f).center_forces (Q.meet f g) cv (cv.openSegment_subset a b ox) u v
  have sub : (Q.quad f).body ⊆ (Q.quad g).body := fun _ h => (all h).2
  have rev := Q.meet g f
  rw [inter_eq_self_of_subset_right sub] at rev
  exact Q.unique (Quad.rigid rev)

private theorem side_in_half (g : Quad) (d : Bool) (i : Fin 4) :
    ∃ b, segment ℝ (g.v i) (g.v (i+1)) ⊆ halfQuad g d b := by
  obtain ⟨b,j,k,hj,hk⟩ : ∃ b j k, halfTriple g d b j = g.v i ∧
      halfTriple g d b k = g.v (i+1) := by
    cases d <;> fin_cases i
    · exact ⟨false,0,1,rfl,rfl⟩
    · exact ⟨false,1,2,rfl,rfl⟩
    · exact ⟨true,2,1,rfl,rfl⟩
    · exact ⟨true,1,0,rfl,rfl⟩
    · exact ⟨true,1,0,rfl,rfl⟩
    · exact ⟨false,0,1,rfl,rfl⟩
    · exact ⟨false,1,2,rfl,rfl⟩
    · exact ⟨true,2,1,rfl,rfl⟩
  refine ⟨b,?_⟩
  rw [← half_hull]
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ ⟨j,hj⟩) (subset_convexHull ℝ _ ⟨k,hk⟩)

private theorem one_half (Q : Grid K F q) (diag : Fin F → Bool)
    {f g : Fin F} (ne : f ≠ g) {z : X}
    (hf : z ∈ (Q.quad f).body) (hg : z ∈ (Q.quad g).body)
    (nov : ∀ k, (Q.quad f).v k ≠ z) :
    ∃ b, (Q.quad f).body ∩ (Q.quad g).body ⊆ Q.triangle diag (f,b) ∧
      ∀ c, z ∈ Q.triangle diag (f,c) ↔ c = b := by
  obtain ⟨i,eq,_⟩ := Q.contact_side ne hf hg nov
  obtain ⟨b,sub⟩ := side_in_half (Q.quad f) (diag f) i
  rw [← eq] at sub
  have hb : z ∈ Q.triangle diag (f,b) := sub ⟨hf,hg⟩
  refine ⟨b,sub,fun c => ⟨fun hc => ?_,fun h => h.symm ▸ hb⟩⟩
  cases b <;> cases c
  · rfl
  · exact (ne (Q.both_halves_owner diag nov ⟨hb,hc⟩ hg)).elim
  · exact (ne (Q.both_halves_owner diag nov ⟨hc,hb⟩ hg)).elim
  · rfl

private theorem strict_half (g : Quad) (d b : Bool) {z : X}
    (hit : z ∈ halfQuad g d b) (nod : z ∉ baseDiagonal g d)
    (nos : ∀ i, z ∉ segment ℝ (g.v i) (g.v (i+1))) :
    ∃ a ∈ stdSimplex ℝ (Fin 3), (∀ k, 0 < a k) ∧ StellarMap.evaluate (halfTriple g d b) a = z := by
  rw [← half_hull, ← StellarMap.eval_simplex] at hit
  obtain ⟨a,ha,eq⟩ := hit
  refine ⟨a,ha,fun k => ?_,eq⟩
  by_contra! nonpos
  have zero := le_antisymm nonpos (ha.1 k)
  have faceHit : z ∈ StellarMap.evaluate (halfTriple g d b) '' Stellar.face ({k}ᶜ : Set (Fin 3)) := by
    refine ⟨a,⟨ha,fun j hj => ?_⟩,eq⟩
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff,not_not] at hj
    exact hj.symm ▸ zero
  have two : ({k}ᶜ : Set (Fin 3)) = {k+1,k+2} := by
    ext j
    exact (by decide : ∀ k j : Fin 3, j ≠ k ↔ j=k+1 ∨ j=k+2) k j
  rw [StellarMap.eval_face,two,Set.image_insert_eq,Set.image_singleton,convexHull_pair] at faceHit
  fin_cases k
  · cases d <;> cases b
    · exact nos 1 faceHit
    · rw [segment_symm] at faceHit
      exact nos 2 faceHit
    · exact nos 2 faceHit
    · rw [segment_symm] at faceHit
      exact nos 3 faceHit
  · rw [segment_symm] at faceHit
    exact nod faceHit
  · cases d <;> cases b
    · exact nos 0 faceHit
    · rw [segment_symm] at faceHit
      exact nos 3 faceHit
    · exact nos 1 faceHit
    · rw [segment_symm] at faceHit
      exact nos 0 faceHit

private theorem no_side (Q : Grid K F q) {f : Fin F} {z : X}
    (only : ∀ h, z ∈ (Q.quad h).body ↔ h = f) (i : Fin 4) :
    z ∉ segment ℝ ((Q.quad f).v i) ((Q.quad f).v (i+1)) := by
  intro hit
  rw [← Q.face_edge_eq] at hit
  obtain ⟨a,b,ne,inc⟩ := Q.twice (Q.face_edge f i)
  have owner (h : Fin F) (hh : h=a ∨ h=b) : h = f := by
    obtain ⟨j,eq⟩ := (inc h).mpr hh
    rw [← eq,Q.face_edge_eq] at hit
    exact (only h).mp (((Q.quad h).sides j).1 hit)
  exact ne ((owner a (Or.inl rfl)).trans (owner b (Or.inr rfl)).symm)

/-- An extra vertex lies strictly inside one prescribed triangle, in positive
    barycentric coordinates, or on the open common edge of exactly two. -/
theorem Refined.incident_triangles (t : Refined Q diag T) {v : X} (hv : v ∈ t.Extra) :
    (∃ j : Fin F × Bool, (∀ k, v ∈ Q.triangle diag k ↔ k = j) ∧
      ∃ a ∈ stdSimplex ℝ (Fin 3), (∀ k, 0 < a k) ∧
        StellarMap.evaluate (halfTriple (Q.quad j.1) (diag j.1) j.2) a = v) ∨
    ∃ j k p r, j ≠ k ∧ p ≠ r ∧ Q.triangle diag j ∩ Q.triangle diag k = segment ℝ p r ∧
      v ∈ openSegment ℝ p r ∧ ∀ l, v ∈ Q.triangle diag l ↔ l = j ∨ l = k := by
  have fresh : ∀ f k, (Q.quad f).v k ≠ v := by
    obtain ⟨_,_,_,_,nov⟩ := hv
    exact nov
  have par {l : Fin F × Bool} (hl : v ∈ Q.triangle diag l) : v ∈ (Q.quad l.1).body :=
    halfQuad_subset _ _ _ hl
  rcases t.incident_quads hv with ⟨f,only⟩ | ⟨f,g,_,_,ne,_,_,inc⟩
  · have eq : Q.triangle diag (f,false) ∩ Q.triangle diag (f,true) =
        baseDiagonal (Q.quad f) (diag f) := halfQuad_inter _ _ false
    by_cases h : v ∈ baseDiagonal (Q.quad f) (diag f)
    · have both := eq.symm ▸ h
      let i : Fin 4 := if diag f then 1 else 0
      refine Or.inr ⟨(f,false),(f,true),(Q.quad f).v i,(Q.quad f).v (i+2),by simp,
        (Q.quad f).inj.ne ((by decide : ∀ i : Fin 4, i ≠ i+2) i),eq,?_,?_⟩
      · change v ∈ segment ℝ ((Q.quad f).v i) ((Q.quad f).v (i+2)) at h
        rw [← insert_endpoints_openSegment] at h
        rcases h with hp|hp|op
        · exact (fresh f _ hp.symm).elim
        · exact (fresh f _ hp.symm).elim
        · exact op
      · rintro ⟨g,c⟩
        constructor
        · intro hit
          have same : g = f := (only g).mp (par hit)
          subst g
          cases c <;> simp
        · rintro (e|e)
          · rw [e]
            exact both.1
          · rw [e]
            exact both.2
    · have hf := (only f).mpr rfl
      rw [← halfQuad_union _ (diag f)] at hf
      obtain ⟨b,hb⟩ : ∃ b, v ∈ Q.triangle diag (f,b) :=
        hf.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      refine Or.inl ⟨(f,b),?_,strict_half _ _ _ hb h (no_side Q only)⟩
      rintro ⟨g,c⟩
      refine ⟨fun hc => ?_,fun e => e.symm ▸ hb⟩
      have same : g = f := (only g).mp (par hc)
      subst g
      rw [← eq] at h
      cases b <;> cases c
      · rfl
      · exact (h ⟨hb,hc⟩).elim
      · exact (h ⟨hc,hb⟩).elim
      · rfl
  · have hf := (inc f).mpr (Or.inl rfl)
    have hg := (inc g).mpr (Or.inr rfl)
    obtain ⟨a,suba,ha⟩ := one_half Q diag ne hf hg (fresh f)
    obtain ⟨b,subb,hb⟩ := one_half Q diag ne.symm hg hf (fresh g)
    obtain ⟨i,eq,op⟩ := Q.contact_side ne hf hg (fresh f)
    refine Or.inr ⟨(f,a),(g,b),(Q.quad f).v i,(Q.quad f).v (i+1),
      fun e => ne (congrArg Prod.fst e),
      (Q.quad f).inj.ne ((by decide : ∀ i : Fin 4, i ≠ i+1) i),?_,op,?_⟩
    · rw [← eq]
      exact Set.Subset.antisymm (Set.inter_subset_inter (halfQuad_subset _ _ _)
        (halfQuad_subset _ _ _)) (fun _ hx => ⟨suba hx,subb ⟨hx.2,hx.1⟩⟩)
    · rintro ⟨l,c⟩
      constructor
      · intro hit
        rcases (inc l).mp (par hit) with e|e
        · subst l
          exact Or.inl (Prod.ext rfl ((ha c).mp hit))
        · subst l
          exact Or.inr (Prod.ext rfl ((hb c).mp hit))
      · rintro (e|e)
        · rw [e]
          exact (ha a).mpr rfl
        · rw [e]
          exact (hb b).mpr rfl

#print axioms Grid.both_halves_owner
#print axioms Refined.incident_triangles

theorem Refined.seam_segment (t : Refined Q diag T) {v : X} (hv : v ∈ t.Extra)
    {j k : Fin F × Bool} (hj : v ∈ Q.triangle diag j) (hk : v ∈ Q.triangle diag k)
    (ne : j ≠ k) : ∃ p r, p ≠ r ∧ Q.triangle diag j ∩ Q.triangle diag k = segment ℝ p r ∧
      v ∈ openSegment ℝ p r ∧ ∀ l, v ∈ Q.triangle diag l ↔ l = j ∨ l = k := by
  rcases t.incident_triangles hv with ⟨a,only,_⟩ | ⟨a,b,p,r,_,diff,eq,op,inc⟩
  · exact (ne (((only j).mp hj).trans ((only k).mp hk).symm)).elim
  rcases (inc j).mp hj with ja|jb <;> rcases (inc k).mp hk with ka|kb
  · exact (ne (ja.trans ka.symm)).elim
  · subst j k
    exact ⟨p,r,diff,eq,op,inc⟩
  · subst j k
    exact ⟨p,r,diff,(Set.inter_comm _ _).trans eq,op,fun l => (inc l).trans or_comm⟩
  · exact (ne (jb.trans kb.symm)).elim

#print axioms Refined.seam_segment


end PolyHex.Prescribed
