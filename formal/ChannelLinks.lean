import ChannelMesh
import RouteConnected

/-!
# Facet connectivity of the installed hexahedra

Only a full common facet links two different cells. Inside a parent
the installed cells form a chain, a singleton, or the empty mesh.
Across parents a common facet is a selected window. An edge or vertex
contact between boundary quadrilaterals cannot create another link.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
open Set Cubical Relation

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)

def Link (i j : N.Index) : Prop :=
  ∃ S, Facet (N.solid i).cell.body S ∧ Facet (N.solid j).cell.body S ∧ i ≠ j

theorem link_symm {i j} (h : N.Link i j) : N.Link j i := by
  obtain ⟨S,a,d,ne⟩ := h
  exact ⟨S,d,a,ne.symm⟩

private def Local {u} (B : O.Batch u) (i j : Fin B.size) : Prop :=
  ∃ S, Facet (B.hex i).cell.body S ∧ Facet (B.hex j).cell.body S ∧ i ≠ j

private theorem local_connected {u} {B : O.Batch u} (h : O.Placed b u B) :
    ∀ i j, ReflTransGen (Local B) i j := by
  cases h with
  | pyramid f T =>
    let L : Fin 4 → Fin 4 → Prop := Local (O.turnBatch T (b f))
    have link (i j : Fin 4) (step : i.val + 1 = j.val) : L i j := by
      obtain ⟨a,d⟩ := T.next_faces (b f) step
      refine ⟨_,(T.hex (b f) i).facet 5,?_,by omega⟩
      rw [a.symm.trans d]
      exact (T.hex (b f) j).facet 4
    have reach (i : Fin 4) : ReflTransGen L 0 i := by
      have one := ReflTransGen.single (link 0 1 rfl)
      have two := one.tail (link 1 2 rfl)
      fin_cases i
      · exact .refl
      · exact one
      · exact two
      · exact two.tail (link 2 3 rfl)
    have sym : Symmetric L := by
      rintro i j ⟨S,a,d,ne⟩
      exact ⟨S,d,a,ne.symm⟩
    exact fun i j => (ReflTransGen.symmetric sym (reach i)).trans (reach j)
  | tetra _ _ _ B num _ =>
    intro i j
    have eq : i = j := Fin.ext (by omega)
    subst j
    exact .refl
  | idle _ B num =>
    intro i
    have bound := i.isLt
    omega

theorem same_parent {i j : N.Index} (eq : i.1 = j.1) : ReflTransGen N.Link i j := by
  rcases i with ⟨u,i⟩
  rcases j with ⟨v,j⟩
  change u = v at eq
  subst v
  exact (local_connected (N.placed u) i j).lift (Sigma.mk u)
    (fun a d ⟨S,ha,hd,ne⟩ => ⟨S,ha,hd,fun h => ne (by cases h; rfl)⟩)

theorem link_step {i j} (h : N.Link i j) : i.1 = j.1 ∨ R.Step i.1 j.1 := by
  by_cases eq : i.1 = j.1
  · exact Or.inl eq
  obtain ⟨S,ai,aj,_⟩ := h
  have sub : S ⊆ (N.solid i).cell.body ∩ (N.solid j).cell.body :=
    subset_inter ai.1.2.2.2.1 aj.1.2.2.2.1
  rcases O.crossing_kind ((N.batch i.1).contact i.2) ((N.batch j.1).contact j.2)
      (N.inside i) (N.inside j) eq (ai.1.1.mono sub) with
      ⟨f,g,of',og,ff,fg,hfg⟩|⟨_,window,_⟩
  · have common := sub.trans hfg.subset
    have sf := ai.2 _ ff.1 (common.trans inter_subset_left)
    have sg := aj.2 _ fg.1 (common.trans inter_subset_right)
    obtain rfl := Q.unique (sf.symm.trans sg)
    exact (eq (of'.symm.trans og)).elim
  · exact Or.inr (O.window_step window)

theorem step_link {u v} (h : R.Step u v) :
    ∃ i j : N.Index, i.1 = u ∧ j.1 = v ∧ N.Link i j := by
  obtain ⟨W,w⟩ := O.window_exists h
  obtain ⟨i,j,hu,hv,ne,a,d,_⟩ := N.paired_window w
  exact ⟨i,j,hu,hv,W,a,d,ne⟩

theorem walk_lift {u v} (h : ReflTransGen R.Step u v) :
    ∀ i j : N.Index, i.1 = u → j.1 = v → ReflTransGen N.Link i j := by
  induction h with
  | refl =>
    intro i j a d
    exact N.same_parent (a.trans d.symm)
  | tail _ step ih =>
    intro i j a d
    obtain ⟨l,r,left,right,link⟩ := N.step_link step
    exact ((ih i l a left).tail link).trans (N.same_parent (right.trans d.symm))

theorem connected (i j : N.Index) :
    ReflTransGen N.Link i j ↔ ReflTransGen R.Step i.1 j.1 := by
  refine ⟨fun h => h.lift' Sigma.fst ?_,fun h => N.walk_lift h i j rfl rfl⟩
  intro k l link
  rcases N.link_step link with eq|step
  · rw [eq]
  · exact .single step

theorem base_owner {i : N.Index} {f : Fin F}
    (a : Facet (N.solid i).cell.body (Q.quad f).body) :
    i.1 = R.owner (R.leaf f) := by
  have sub : (Q.quad f).body ⊆ (N.solid i).cell.body ∩ frontier K :=
    subset_inter a.1.2.2.2.1 (fun x hx => (Q.skin x).mpr ⟨f,hx⟩)
  rcases N.trace i with empty|⟨g,own,eq,fac⟩
  · obtain ⟨x,hx⟩ := a.1.1
    exact (empty.subset (sub hx)).elim
  obtain rfl := Q.unique (a.2 _ fac.1 (sub.trans eq.subset))
  exact own.symm

theorem leaves_connected {i j : N.Index} {f g : Fin F}
    (a : Facet (N.solid i).cell.body (Q.quad f).body)
    (d : Facet (N.solid j).cell.body (Q.quad g).body) :
    ReflTransGen N.Link i j ↔ f = g ∨ f = R.partner g := by
  rw [N.connected,N.base_owner a,N.base_owner d]
  exact R.leaves_connected f g

noncomputable def path (i : N.Index) : R.track.Paths :=
  R.track.path (Classical.choose ((N.batch i.1).used i.2))

theorem visits (i : N.Index) : R.Visits (N.path i) i.1 :=
  ⟨_,rfl,Classical.choose_spec ((N.batch i.1).used i.2)⟩

theorem path_connected (i j : N.Index) :
    ReflTransGen N.Link i j ↔ N.path i = N.path j :=
  (N.connected i j).trans (R.same_component (N.visits i) (N.visits j))

theorem base_path {i : N.Index} {f : Fin F}
    (a : Facet (N.solid i).cell.body (Q.quad f).body) :
    N.path i = R.track.path (R.leaf f) :=
  R.disjoint (N.visits i) ⟨R.leaf f,rfl,(N.base_owner a).symm⟩

theorem path_surjective : Function.Surjective N.path := by
  intro P
  obtain ⟨f,_,_,pair⟩ := R.path_pair P
  obtain ⟨i,hi⟩ := N.base f
  exact ⟨i,(N.base_path hi).trans ((pair f).mpr (Or.inl rfl))⟩

/-- Every component of the installed solids meets precisely the two
    prescribed faces of its retained route as full facets. -/
theorem two_bases (i : N.Index) :
    ∃ f g, f ≠ g ∧ ∀ h, (∃ j, ReflTransGen N.Link i j ∧
      Facet (N.solid j).cell.body (Q.quad h).body) ↔ h = f ∨ h = g := by
  obtain ⟨f,g,ne,pair⟩ := R.path_pair (N.path i)
  refine ⟨f,g,ne,?_⟩
  intro h
  rw [← pair h]
  constructor
  · rintro ⟨j,reach,base⟩
    exact ((N.path_connected _ _).mp reach).trans (N.base_path base) |>.symm
  · intro eq
    obtain ⟨j,base⟩ := N.base h
    exact ⟨j,(N.path_connected _ _).mpr (eq.symm.trans (N.base_path base).symm),base⟩

#print axioms Link
#print axioms link_symm
#print axioms same_parent
#print axioms link_step
#print axioms step_link
#print axioms walk_lift
#print axioms connected
#print axioms base_owner
#print axioms leaves_connected
#print axioms path
#print axioms visits
#print axioms path_connected
#print axioms base_path
#print axioms path_surjective
#print axioms two_bases

end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
