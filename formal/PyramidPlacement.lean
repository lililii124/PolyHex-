import InsertBase
import SingletonPatch
import PeakCount

/-!
# A distinct rational interior apex under every quadrilateral

The insertion and removal operations agree on their actual lists of
geometric tetrahedra. This identifies the two new base cones even after
reindexing and supplies the parent of every other new tetrahedron.
-/

namespace PolyHex.Prescribed
open Cubical Set
variable {K : Set X} {F q T U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

/-- Replace exactly the star of one temporary diagonal point. -/
theorem place_one (d : Domain K) (t : Compatible Q diag T) (f : Fin F) :
    ∃ N z, ∃ s : Compatible Q diag N, PyramidStep t f z s := by
  let m := Q.diagPoint diag f
  obtain ⟨U,r,extra,rat,eq,descr⟩ := t.insert_grid f
  have hv : m ∈ r.Extra := extra.symm.subset rfl
  have sub (b) : Q.triangle diag (f,b) ⊆ r.star m :=
    (t.triangles_inside f b).trans eq.symm.subset
  obtain ⟨g,one⟩ := r.one_patches extra.subset sub
  obtain ⟨n,p,faces⟩ := Refined.patches_indexed hv g
  obtain ⟨c⟩ := p.shell.fill (r.star_compact m) (r.extra_kernel d hv)
  obtain ⟨N,s,drop,rs,cells⟩ := p.splice_at hv c
  have clean : s.Clean := by
    apply s.clean_of_empty
    exact Set.Subset.antisymm (fun _ h => ((drop h).2 (extra.subset (drop h).1)).elim)
      (empty_subset _)
  have same (i) (hi : m ∉ Tet (t.vertices i)) : ∃ j, r.vertices j = t.vertices i :=
    (descr _).mpr ⟨i,Or.inl ⟨hi,rfl⟩⟩
  have parent (j) : ∃ i, r.vertices j ∈ children (t.vertices i) m :=
    (descr _).mp ⟨j,rfl⟩
  have cone (i) : Tet (c.vertices i) = peak c.center (Tri (p.shell.vertices i)) :=
    PyramidFaces.tet_eq _ _
  refine ⟨N,c.center,s.compatible d clean,interior_mono (r.star_subset m) c.inside,c.rational,
    fun rq rt => rs (rat rq rt),?_,?_,?_,?_⟩
  · intro i hi hit
    obtain ⟨j,hj⟩ := same i hi
    have miss : m ∉ Tet (r.vertices j) := by rw [hj]; exact hi
    have atj : c.center ∈ Tet (r.vertices j) := by rw [hj]; exact hit
    exact (p.seam hv j miss ⟨interior_subset c.inside,atj⟩).2 c.inside
  · intro i hi
    obtain ⟨j,hj⟩ := same i hi
    have miss : m ∉ Tet (r.vertices j) := by rw [hj]; exact hi
    exact (cells _).mpr (Or.inr ⟨j,miss,congrArg Tet hj⟩)
  · intro b
    let j : Refined.Through Q diag m := ⟨(f,b),(Q.diag_through diag f (f,b)).mpr rfl⟩
    let k : Fin (g j).count := ⟨0,by rw [(one j).1]; exact zero_lt_one⟩
    obtain ⟨i,h⟩ := (faces (Q.triangle diag (f,b))).mpr (Or.inr ⟨j,k,(one j).2 k⟩)
    exact (cells _).mpr (Or.inl ⟨i,(cone i).trans (congrArg (peak c.center) h)⟩)
  · intro j
    change (∃ b, Tet (s.vertices j) = _) ∨ _
    rcases (cells _).mp ⟨j,rfl⟩ with ⟨i,hi⟩ | ⟨i,miss,hi⟩
    · have body := hi.symm.trans (cone i)
      rcases (faces _).mp ⟨i,rfl⟩ with ⟨k,a,apex,hk⟩ | ⟨u,k,hk⟩
      · obtain ⟨l,hl⟩ := parent k
        obtain ⟨hit,b,miss,hb⟩ := child_opposite (t.independent l) hl apex
        exact Or.inr ⟨l,Or.inr ⟨hit,b,miss,body.trans
          (congrArg (peak c.center) (hk.symm.trans hb))⟩⟩
      · have eqf := (Q.diag_through diag f u.val).mp u.property
        have tri : Tri (p.shell.vertices i) = Q.triangle diag (f,u.val.2) :=
          hk.symm.trans (((one u).2 k).trans (congrArg (Q.triangle diag) (Prod.ext eqf rfl)))
        exact Or.inl ⟨u.val.2,body.trans (congrArg (peak c.center) tri)⟩
    · obtain ⟨l,hl⟩ := parent i
      obtain ⟨away,old⟩ := child_away hl miss
      exact Or.inr ⟨l,Or.inl ⟨away,hi.symm.trans (congrArg Tet old)⟩⟩

theorem pyramid_steps : PyramidSteps := by
  intro K F q T Q diag d t f
  exact place_one d t f

theorem prepare (d : Domain K) (t : Compatible Q diag T) :
    ∃ U, ∃ r : Compatible Q diag U, ∃ z, Peaks r Set.univ z ∧
      (Q.Rational → t.Rational → r.Rational) ∧ U ≤ 8*T + 2*F ∧ U ≤ 12*T :=
  peaks_bound pyramid_steps d t

#print axioms place_one
#print axioms pyramid_steps
#print axioms prepare

end PolyHex.Prescribed
