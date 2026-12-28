"""Local proof edits for Lean 4.35. Source statements stay unchanged.

Run after migrate435.update. New IsExtreme stores only the left endpoint.
Where a proof needs both endpoints, the symmetric lemma in StellarMap supplies
them. All replacements match complete proof fragments, not declaration headers.
"""

EDITS = {
    'ExactSkin': [
        ('have p := e.2 (g.corners 0)', 'have p := e.bothEnds (g.corners 0)'),
        ('have r := e.2 (g.corners 1)', 'have r := e.bothEnds (g.corners 1)'),
        ('(M.mesh.meet i j).2 (a.1 hx)', '(M.mesh.meet i j).bothEnds (a.1 hx)'),
        ('exact ⟨⟨hx,s.1⟩,hy,s.2⟩', 'exact ⟨hx,s⟩'),
        ('hj.1.2.2.2.2 (ex.1 (left_mem_segment', 'hj.1.2.2.2.bothEnds (ex.1 (left_mem_segment'),
    ],
    'SelectedEdges': [
        ('(Q.meet f g).2 (hj.1 hx)', '(Q.meet f g).bothEnds (hj.1 hx)'),
        ('obtain ⟨xk,yk⟩ := hk.2', 'have xk := hk.2'),
        ('exact ⟨⟨hx,xk⟩, ⟨hy,yk⟩⟩', 'exact ⟨hx,xk⟩'),
        ('(Q.edge_contact j k).2 (left_mem_segment', '(Q.edge_contact j k).bothEnds (left_mem_segment'),
    ],
    'CubeFaces': [
        ("""    exact ⟨⟨hx,endpoint_lock _ px py ha hb hab he⟩,
      ⟨hy,endpoint_lock _ py px hb ha ((add_comm _ _).trans hab) ((add_comm _ _).trans he)⟩⟩""",
         """    exact ⟨hx,endpoint_lock _ px py ha hb hab he⟩"""),
        ('(ex.2 hx hy hz hs).1', 'ex.2 hx hy hz hs'),
    ],
    'Center': [
        ('(ex.2 hy hw hit seg).1', 'ex.2 hy hw hit seg'),
        ('(ex.2 hx (ex.1 (incl hw)) (incl (mem fin ne)) seg).1',
         'ex.2 hx (ex.1 (incl hw)) (incl (mem fin ne)) seg'),
    ],
    'QuadWedge': [
        ('open Cubical Prescribed Set\n', 'open Cubical Prescribed Set Module\n'),
        ('(hE.2 (vertex g 0) (vertex g 2) hz h02).2',
         'hE.right_mem_of_mem_openSegment (vertex g 0) (vertex g 2) hz h02'),
    ],
    'PlaneCut': [
        ("""  have q : b * (normal L s i y - level d s i) = 0 := by
    linarith only [left, right, eq, combine]
  exact ⟨⟨hx, (on_plane L d s i x).mp (sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left ha.ne'))⟩,
    ⟨hy, (on_plane L d s i y).mp (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left hb.ne'))⟩⟩""",
         """  exact ⟨hx, (on_plane L d s i x).mp (sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left ha.ne'))⟩"""),
        ('(cell_extreme L d s i).2 hx hy', '(cell_extreme L d s i).bothEnds hx hy'),
        ('exact ⟨⟨hx,fun i => (transfer i).1⟩, ⟨hy,fun i => (transfer i).2⟩⟩',
         'exact ⟨hx,fun i => (transfer i).1⟩'),
    ],
    'PyramidFaces': [
        ('obtain ⟨xe, ye⟩ := ex.2', 'obtain ⟨xe, ye⟩ := ex.bothEnds'),
    ],
    'MovingLines': [
        ('exact lt.not_le (mx', 'exact not_le_of_gt lt (mx'),
    ],
    'ApertureFaces': [
        ('    have lowx : L x ≤ c := left hx\n', ''),
        ("""    refine ⟨⟨hx,show c ≤ L x from le_of_not_gt ?_⟩,hy,show c ≤ L y from le_of_not_gt ?_⟩
    · intro bad
      exact (not_lt_of_ge up) ((add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left bad pu) (mul_le_mul_of_nonneg_left lowy pv.le)).trans_eq one)
    · intro bad
      exact (not_lt_of_ge up) ((add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left lowx pu.le) (mul_lt_mul_of_pos_left bad pv)).trans_eq one)""",
         """    refine ⟨hx,show c ≤ L x from le_of_not_gt ?_⟩
    intro bad
    exact (not_lt_of_ge up) ((add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left bad pu) (mul_le_mul_of_nonneg_left lowy pv.le)).trans_eq one)"""),
        ('exact strict.not_le bad', 'exact not_le_of_gt strict bad'),
    ],
    'FacetGeometry': [
        ('refine (e.2 hx inside s ?_).1', 'refine e.2 hx inside s ?_'),
        ('obtain ⟨p,q⟩ := (m.meet i j).2', 'have p := (m.meet i j).2'),
        ('exact ⟨⟨hx,p.2⟩,hy,q.2⟩', 'exact ⟨hx,p.2⟩'),
    ],
    'HullVertices': [
        ('hf.isClosed_convexHull.closure_eq', '(hf.isClosed_convexHull ℝ).closure_eq'),
        ('(hf.inter_of_left E).isCompact_convexHull\n', '(hf.inter_of_left E).isCompact_convexHull ℝ\n'),
        ('have both (i : I) (hi : i ∈ J) :=', 'have touch (i : I) (hi : i ∈ J) :='),
        ('exact ⟨⟨hx,fun i hi => (both i hi).1.2⟩, ⟨hy,fun i hi => (both i hi).2.2⟩⟩',
         'exact ⟨hx,fun i hi => (touch i hi).2⟩'),
        ('(ex.2 hy.1 step hx (extend_segment x y pos)).1',
         'ex.2 hy.1 step hx (extend_segment x y pos)'),
    ],
    'FlagContact': [
        ('obtain ⟨h1,h2⟩ := st.2', 'obtain ⟨h1,h2⟩ := st.bothEnds'),
        ('obtain ⟨h3,h4⟩ := f.2', 'have h3 := f.2'),
        ('exact ⟨⟨hx,h3⟩,⟨hy,h4⟩⟩', 'exact ⟨hx,h3⟩'),
        ('(ex.2 hx hy ⟨rad.member,hit⟩ seg).1.2', '(ex.2 hx hy ⟨rad.member,hit⟩ seg).2'),
        ('(ex.2 (h.radial 0).member (tail_hull_sub h base) ⟨h0,hf⟩ seg).1.2',
         '(ex.2 (h.radial 0).member (tail_hull_sub h base) ⟨h0,hf⟩ seg).2'),
        ('(ex.2 (h.radial 0).member ht hit (ray_between hs lt)).1',
         'ex.2 (h.radial 0).member ht hit (ray_between hs lt)'),
        ('(ex.2 hx hy hc seg).1', 'ex.2 hx hy hc seg'),
    ],
    'FlagCover': [
        ('(lt_add_of_pos_right (g y) (mul_pos ht pos)).not_le bound',
         'not_le_of_gt (lt_add_of_pos_right (g y) (mul_pos ht pos)) bound'),
        ('(ex.2 (ex.1 hcE) step hy (extend_segment y c pos)).2',
         '(ex.right_mem_of_mem_openSegment (ex.1 hcE) step hy (extend_segment y c pos))'),
    ],
    'BoundaryTriangles': [
        ('obtain ⟨py,ey⟩ := u.on_half hy', 'have py := (u.on_half hy).1'),
        ('obtain ⟨zx,zy⟩ := (add_eq_zero_iff_of_nonneg', 'obtain ⟨zx,_⟩ := (add_eq_zero_iff_of_nonneg'),
        ("""  exact ⟨ex ((mul_eq_zero.mp zx).resolve_left hs.ne'),
    ey ((mul_eq_zero.mp zy).resolve_left ht.ne')⟩""",
         """  exact ex ((mul_eq_zero.mp zx).resolve_left hs.ne')"""),
        ('(Q.meet g f).2 ha hc', '(Q.meet g f).bothEnds ha hc'),
        ('(extreme.2 hx.2 hy.2 hp).1', 'extreme.2 hx.2 hy.2 hp'),
        ('(Q.meet f g).2 (sub₁ hx)', '(Q.meet f g).bothEnds (sub₁ hx)'),
        ("""  exact ⟨⟨hx,Q.stays_in_half eq u xm ym hz.2 hs⟩,
    ⟨hy,Q.stays_in_half eq u ym xm hz.2 (by rw [openSegment_symm]; exact hs)⟩⟩""",
         """  exact ⟨hx,Q.stays_in_half eq u xm ym hz.2 hs⟩"""),
    ],
    'CubePosetWalk': [
        ('finite.isCompact_convexHull dis', '(finite.isCompact_convexHull ℝ) dis'),
        ("""    exact (off hv).2 ((ex.2 (off hv).1 (ex.1 hy) hit
      ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩).1)""",
         """    exact (off hv).2 (ex.2 (off hv).1 (ex.1 hy) hit
      ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩)"""),
    ],
    'HexExpose': [
        ('refine ⟨mem_body p u,?_⟩', 'refine mem_extremePoints.mpr ⟨mem_body p u,?_⟩'),
        ('exact ⟨⟨hx,e.1⟩,⟨hy,e.2⟩⟩', 'exact ⟨hx,e.1⟩'),
    ],
    'HexTangent': [
        ('(ex.2 rest (hy i) inside ⟨a/c,w i/c,div_pos ha hc,div_pos pos hc,?_,?_⟩).2',
         'ex.right_mem_of_mem_openSegment rest (hy i) inside ⟨a/c,w i/c,div_pos ha hc,div_pos pos hc,?_,?_⟩'),
    ],
    'TurnContact': [
        ('exact small.not_le large', 'exact not_le_of_gt small large'),
    ],
    'FanContacts': [
        ('obtain ⟨a,b⟩ := e.2 (s hx)', 'have a := e.2 (s hx)'),
        ('exact ⟨⟨hx,a.2⟩,hy,b.2⟩', 'exact ⟨hx,a.2⟩'),
        ('obtain ⟨a,b⟩ := ex.2 hx hy', 'obtain ⟨a,b⟩ := ex.bothEnds hx hy'),
        ('obtain ⟨c,d⟩ := other.2', 'have c := other.2'),
        ('exact ⟨⟨hx,c.1⟩,hy,d.1⟩', 'exact ⟨hx,c.1⟩'),
    ],
    'LayerExtreme': [
        ('obtain ⟨memv,memw⟩ := face.2', 'have memv := face.2'),
        ('exact ⟨⟨v,memv,k,hk,rfl⟩,⟨w,memw,l,hl,rfl⟩⟩', 'exact ⟨v,memv,k,hk,rfl⟩'),
    ],
    'CompatibleTransport': [
        ('obtain ⟨left,right⟩ := ex.2 hx hy hz mem', 'have left := ex.2 hx hy hz mem'),
        ('exact ⟨mem_image_of_mem _ left,mem_image_of_mem _ right⟩',
         'exact mem_image_of_mem _ left'),
    ],
    'EdgeLink': [
        ('obtain ⟨left,right⟩ := base.2.2.2.2', 'obtain ⟨left,right⟩ := base.2.2.2.bothEnds'),
    ],
    'TetInsertion': [
        ("""  exact ha (ex.2 hv (ex.1 hy) hx
    ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩).1""",
         """  exact ha (ex.2 hv (ex.1 hy) hx
    ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩)"""),
    ],
    'CutGrid': [
        ('(cell_extreme P.form P.offset s i).2 hx hy', '(cell_extreme P.form P.offset s i).bothEnds hx hy'),
        ("""  exact ⟨⟨hx,(P.triangle j x).mpr ⟨fun i => (w i).1,p.1.2⟩⟩,
    hy,(P.triangle j y).mpr ⟨fun i => (w i).2,p.2.2⟩⟩""",
         """  exact ⟨hx,(P.triangle j x).mpr ⟨fun i => (w i).1,p.2⟩⟩"""),
    ],
    'FanInterpolation': [
        ('exact k.not_le (finrank_vectorSpan_range_le', 'exact not_le_of_gt k (finrank_vectorSpan_range_le'),
    ],
    'TileSplit': [
        ("""    exact ⟨⟨hx,mul_left_cancel₀ hu.ne' (le_antisymm ax (by linarith only [hz,eq,by']))⟩,
      ⟨hy,mul_left_cancel₀ hv.ne' (le_antisymm by' (by linarith only [hz,eq,ax]))⟩⟩""",
         """    exact ⟨hx,mul_left_cancel₀ hu.ne' (le_antisymm ax (by linarith only [hz,eq,by']))⟩"""),
    ],
    'RadialDistinct': [
        ('(neg_nonpos.mpr (up _ hw)).not_lt hpos', 'not_lt_of_ge (neg_nonpos.mpr (up _ hw)) hpos'),
    ],
    'Rational': [
        ('open Prescribed RealWeights Set\n', 'open Prescribed RealWeights Set Module\n'),
    ],
    'TrianglePlanes': [
        ('open Set Prescribed Cubical Rational RealWeights\n',
         'open Set Prescribed Cubical Rational RealWeights Module\n'),
    ],
    'TurnBands': [
        ('(finite_range referencePyramid).isCompact_convexHull\n',
         '(finite_range referencePyramid).isCompact_convexHull ℝ\n'),
    ],
    'FlagPurity': [
        ('(finite_range (center ∘ A)).isCompact_convexHull.isClosed\n',
         '((finite_range (center ∘ A)).isCompact_convexHull ℝ).isClosed\n'),
        ('(finite_range (center ∘ A)).isCompact_convexHull.isClosed) (thin n small)',
         '((finite_range (center ∘ A)).isCompact_convexHull ℝ).isClosed) (thin n small)'),
    ],
    'ConeGrid': [
        ('(finite_range (v i)).isCompact_convexHull.isClosed',
         '((finite_range (v i)).isCompact_convexHull ℝ).isClosed'),
    ],
    'PlanarSides': [
        ('refine lt_of_le_not_le (affineSpan_mono', 'refine lt_of_le_not_ge (affineSpan_mono'),
    ],
    'PlanarFan': [
        ('(P.finite.inter_of_left _).isCompact_convexHull\n',
         '(P.finite.inter_of_left _).isCompact_convexHull ℝ\n'),
    ],
    'StarCone': [
        ('(finite_range (s.vertices i)).isCompact_convexHull.isClosed',
         '((finite_range (s.vertices i)).isCompact_convexHull ℝ).isClosed'),
    ],
    'HexLattice': [
        ('(finite_range p).isCompact_convexHull.isClosed',
         '((finite_range p).isCompact_convexHull ℝ).isClosed'),
    ],

}


def update(n, s):
    for old, new in EDITS.get(n, ()):
        count = s.count(old)
        if count != 1:
            raise ValueError(f"{n}: expected exactly one {old!r}, saw {count}")
        s = s.replace(old, new)
    return s
