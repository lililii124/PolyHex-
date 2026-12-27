import IncidentQuad
import FoldPlanes
import WedgeKernel
import StarVisibility
import Retile
import AutomaticAssembly

/-!
# Visibility and coning at every extra boundary vertex

A neighborhood of the vertex avoids the finitely many quadrilaterals
missing it. Those through it lie in a plane or on the two sides of a fold.
This yields an open kernel for the *whole* closed star, also at a reflex edge.
-/

namespace PolyHex.Prescribed
open Set Cubical
variable {K : Set X} {F q T n : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {v : X}

theorem Grid.quads_near (Q : Grid K F q) (v : X) :
    ∃ U : Set X, IsOpen U ∧ v ∈ U ∧
      ∀ x ∈ U ∩ frontier K, ∃ f, v ∈ (Q.quad f).body ∧ x ∈ (Q.quad f).body := by
  let I := {i : Fin F // v ∉ (Q.quad i).body}
  let U := (⋃ i : I, (Q.quad i.val).body)ᶜ
  have op : IsOpen U := (isClosed_iUnion_of_finite (fun i : I =>
    (finite_range (Q.quad i.val).v).isClosed_convexHull)).isOpen_compl
  refine ⟨U,op,?_,?_⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact i.property hi
  · rintro x ⟨hx,fr⟩
    obtain ⟨i,hi⟩ := (Q.skin x).mp fr
    exact ⟨i,by_contra fun miss => hx (mem_iUnion.mpr ⟨⟨i,miss⟩,hi⟩),hi⟩

namespace Refined
variable (t : Refined Q diag T)

theorem near_fold (hv : v ∈ t.Extra) :
    ∃ U : Set X, IsOpen U ∧ v ∈ U ∧ ∃ L M : X →ₗ[ℝ] ℝ,
      (∃ w, L w < 0 ∧ M w < 0) ∧ OnFold (U ∩ frontier K) v L M := by
  obtain ⟨U,o,m,h⟩ := Q.quads_near v
  refine ⟨U,o,m,?_⟩
  rcases t.incident_quads hv with ⟨f,one⟩ | ⟨f,g,i,j,_,eq,_,two⟩
  · obtain ⟨L,n,z⟩ := (Q.quad f).plane ((one f).mpr rfl)
    refine Quad.flat_fold n ?_
    intro x hx
    obtain ⟨k,hk,hxk⟩ := h x hx
    rw [(one k).mp hk] at hxk
    exact z _ hxk
  · have fg := (Q.face_edge_eq f i).symm.trans
      ((congrArg Q.edge eq).trans (Q.face_edge_eq g j))
    have inc := ((Q.quad g).sides j).1
    have rev := ((Q.quad f).sides i).1
    rw [← fg] at inc
    rw [fg] at rev
    obtain ⟨L,M,w,height⟩ := (Q.quad f).folded (Q.quad g)
      ((two f).mpr (Or.inl rfl)) ((two g).mpr (Or.inr rfl)) i j
      (inc (left_mem_segment _ _ _)) (inc (right_mem_segment _ _ _))
      (rev (left_mem_segment _ _ _)) (rev (right_mem_segment _ _ _))
    refine ⟨L,M,w,fun x hx => height x ?_⟩
    obtain ⟨k,hk,hxk⟩ := h x hx
    rcases (two k).mp hk with rfl|rfl
    · exact Or.inl hxk
    · exact Or.inr hxk

theorem local_kernel (d : Domain K) (hv : v ∈ t.Extra) : LocalKernel K v := by
  obtain ⟨U,o,m,L,M,both,skin⟩ := t.near_fold hv
  obtain ⟨_,_,_,fr,_⟩ := hv
  exact wedge_kernel d o m fr L M both skin

theorem extra_kernel (d : Domain K) (hv : v ∈ t.Extra) : HasKernel (t.star v) :=
  t.star_kernel hv (t.local_kernel d hv)

theorem displace (d : Domain K) (hv : v ∈ t.Extra) {U : Set X} (o : IsOpen U) (m : v ∈ U) :
    ∃ z ∈ U ∩ interior K, RationalPoint z ∧ Cone.Visible (t.star v) z := by
  obtain ⟨W,op,lim,sub,vis⟩ := t.star_viewpoints hv (t.local_kernel d hv)
  obtain ⟨z,hz,r⟩ := PolyHex.Rational.open_choice (o.inter op)
    (Nonempty.of_closure ⟨v,o.inter_closure ⟨m,lim⟩⟩)
  exact ⟨z,⟨hz.1,interior_maximal (sub.trans (t.star_subset v)) op hz.2⟩,r,vis _ hz.2⟩

theorem drop_of_surface (d : Domain K) (hv : v ∈ t.Extra) (p : t.Retile v n) :
    t.Drops v := p.splice hv (t.extra_kernel d hv)

end Refined

/-- Only a surface triangulation is requested at a single extra vertex.
    The viewpoint and the tetrahedra are constructed after this choice. -/
def SurfaceStep : Prop :=
  ∀ {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag}, Domain K → ¬HasKernel K →
    ∀ t : Refined Q diag T, t.Extra.Nonempty → ∃ v ∈ t.Extra, ∃ n, Nonempty (t.Retile v n)

theorem prescribed_start (step : SurfaceStep) (d : Domain K) (Q : Grid K F q)
    (diag : Fin F → Bool) :
    ∃ T, ∃ r : Compatible Q diag T, Q.Rational → r.Rational := by
  by_cases h : HasKernel K
  · exact ⟨_,start_kernel d h Q diag⟩
  · apply Refined.cleanup d
    intro T t ne
    obtain ⟨v,hv,n,⟨p⟩⟩ := step d h t ne
    exact ⟨v,hv,t.drop_of_surface d hv p⟩

theorem via_surface {a b k : ℕ} (step : SurfaceStep) (build : LocalConstruction a b k) :
    TheoremOne := by
  apply reduce_local _ build
  intro K F q d _ Q
  exact ⟨fun _ => false,prescribed_start step d Q _⟩

#print axioms Grid.quads_near
#print axioms Refined.near_fold
#print axioms Refined.local_kernel
#print axioms Refined.extra_kernel
#print axioms Refined.displace
#print axioms Refined.drop_of_surface
#print axioms prescribed_start
#print axioms via_surface

end PolyHex.Prescribed
