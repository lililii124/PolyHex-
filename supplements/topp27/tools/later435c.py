"""Lean 4.35 proof edits for the twenty-first through fifty-third units.

The compiler now stores the left endpoint constraint of an extreme face.
Use symmetry when an existing argument requires the other endpoint.
"""

EDITS = {
    'TetPassage': [
        ('have both := e.2 (subset moving hx)', 'have left := e.2 (subset moving hx)'),
        ('exact ⟨⟨hx,both.1⟩,hy,both.2⟩', 'exact ⟨hx,left⟩'),
    ],
    'PanelSystem': [
        ('exact ⟨⟨hx,hit.1.2.1⟩,⟨hy,hit.2.2.1⟩⟩', 'exact ⟨hx,hit.2.1⟩'),
    ],
    'PeakFaces': [
        ('obtain ⟨one,two⟩ := (add_eq_zero_iff_of_nonneg',
         'obtain ⟨one,_⟩ := (add_eq_zero_iff_of_nonneg'),
        ("""  exact ⟨(side x hx).2 (sub_eq_zero.mp ((mul_eq_zero.mp one).resolve_left ha.ne')),
    (side y hy).2 (sub_eq_zero.mp ((mul_eq_zero.mp two).resolve_left hb.ne'))⟩""",
         """  exact (side x hx).2 (sub_eq_zero.mp ((mul_eq_zero.mp one).resolve_left ha.ne'))"""),
    ],
    'PeakLateral': [
        ("""    · exact (ex.2 hu hw projected ⟨_,_,div_pos (mul_pos ha pos) ht,
        div_pos (mul_pos hb p) ht,sum,rfl⟩).1""",
         """    · exact ex.2 hu hw projected ⟨_,_,div_pos (mul_pos ha pos) ht,
        div_pos (mul_pos hb p) ht,sum,rfl⟩"""),
        ("""  exact ⟨g.peak_endpoint full cv ex hx hy hp seg,
    g.peak_endpoint full cv ex hy hx hp (by rw [openSegment_symm]; exact seg)⟩""",
         """  exact g.peak_endpoint full cv ex hx hy hp seg"""),
    ],
    'PeakSideFacets': [
        ('extreme.2 (ex.1 hx) (ex.1 hy) between',
         '(mem_extremePoints.mp extreme).2 x (ex.1 hx) y (ex.1 hy) between'),
        ('((p.base_extreme hf).2 apex (peak_base _ _ hu) hit line).1',
         '((p.base_extreme hf).2 apex (peak_base _ _ hu) hit line)'),
        ('obtain ⟨xs,ys⟩ := h.2.2.2.2 (peak_base', 'have xs := h.2.2.2.2 (peak_base'),
        ('exact ⟨⟨hx,xs⟩,hy,ys⟩', 'exact ⟨hx,xs⟩'),
    ],
    'PeakMixed': [
        ('obtain ⟨l,m⟩ := (p.exposed_half f i h b).2', 'have l := (p.exposed_half f i h b).2'),
        ('exact ⟨⟨hx,l.2⟩,hy,m.2⟩', 'exact ⟨hx,l.2⟩'),
        ('obtain ⟨l,m⟩ := (r.contact i j).2', 'have l := (r.contact i j).2'),
        ('exact ⟨⟨hx,join (eq.subset l.2)⟩,hy,join (eq.subset m.2)⟩',
         'exact ⟨hx,join (eq.subset l.2)⟩'),
    ],
    'MirrorTetCuts': [
        ('(tri_meet k l).2 (tip_mem k false)', '(tri_meet k l).bothEnds (tip_mem k false)'),
    ],
    'TriangleSides': [
        ('(contact.2 hx (suba hp) ⟨ca.openSegment_subset hx (suba hp) seg,hitB⟩ seg).1.2',
         '(contact.2 hx (suba hp) ⟨ca.openSegment_subset hx (suba hp) seg,hitB⟩ seg).2'),
    ],
    'OpeningRemainder': [
        ('(ex.2 hy hw ⟨radial.member,hz⟩ seg).1.2', '(ex.2 hy hw ⟨radial.member,hz⟩ seg).2'),
    ],
    'HexFrontier': [
        ('(hL y hy).not_le (ym.2 x xc)', 'not_le_of_gt (hL y hy) (ym.2 x xc)'),
        ("""  exact ((c.facet f).1.2.2.2.2 hx (c.face_sub f hy) hit
    ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩).1""",
         """  exact (c.facet f).1.2.2.2.2 hx (c.face_sub f hy) hit
    ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩"""),
        ('((c.facet g).1.2.2.2.2 (c.face_sub f hy) (c.face_sub f hz) hg seg).1',
         '(c.facet g).1.2.2.2.2 (c.face_sub f hy) (c.face_sub f hz) hg seg'),
    ],
    'LateralRest': [
        ('(b.1.2.2.2.2 (c.face_sub f hz) (c.face_sub f hy) hx h).1',
         'b.1.2.2.2.2 (c.face_sub f hz) (c.face_sub f hy) hx h'),
    ],
    'MirrorBandSites': [
        ('obtain ⟨a,b⟩ := f.2 (D.patch_sub _ hx)', 'have a := f.2 (D.patch_sub _ hx)'),
        ('exact ⟨⟨hx,a⟩,hy,b⟩', 'exact ⟨hx,a⟩'),
    ],
    'MirrorBandRim': [
        ('obtain ⟨a,b⟩ := (D.halfBand.facet 4).1.2.2.2.2',
         'have a := (D.halfBand.facet 4).1.2.2.2.2'),
        ('exact ⟨⟨hx,a⟩,hy,b⟩', 'exact ⟨hx,a⟩'),
        ('(D.middle_extreme j).2 (D.point_extreme', '(D.middle_extreme j).bothEnds (D.point_extreme'),
    ],
    'TileAlong': [
        ('obtain ⟨l,r⟩ := (m.meet a b).2', 'have l := (m.meet a b).2'),
        ('exact ⟨⟨hx,mem_iUnion.mpr ⟨j,l.2⟩⟩,⟨hy,mem_iUnion.mpr ⟨j,r.2⟩⟩⟩',
         'exact ⟨hx,mem_iUnion.mpr ⟨j,l.2⟩⟩'),
    ],
    'ResidualInterfaces': [
        ('((p.piece_meet R.split u v).2 (sub hy) (sub hz) ⟨hu,hv⟩ line).1.2',
         '((p.piece_meet R.split u v).2 (sub hy) (sub hz) ⟨hu,hv⟩ line).2'),
    ],
    'ColumnColor': [
        ('(((H.facet 4).1.2.2.2.2 u v h hx).2)',
         '((H.facet 4).1.2.2.2.right_mem_of_mem_openSegment u v h hx)'),
        ('(((H.facet 5).1.2.2.2.2 u v h hx).1)', '((H.facet 5).1.2.2.2.2 u v h hx)'),
    ],
    'GlobalAlong': [
        ('obtain ⟨xa,ya⟩ := meet.2', 'obtain ⟨xa,ya⟩ := meet.bothEnds'),
        ('obtain ⟨xb,yb⟩ := (h a).2', 'have xb := (h a).2'),
        ('exact ⟨⟨hx,xb.2⟩,⟨hy,yb.2⟩⟩', 'exact ⟨hx,xb.2⟩'),
    ],
    'ToppOwners': [
        ('((r.contact i j).2 (sub hx) (sub rad.member) ⟨sub yt,yj⟩ o).2.2',
         '((r.contact i j).right_mem_of_mem_openSegment (sub hx) (sub rad.member) ⟨sub yt,yj⟩ o).2'),
    ],
    'TetPotential': [
        ('exact ⟨fun j hj => (aux j hj).1.2,fun j hj => (aux j hj).2.2⟩',
         'exact fun j hj => (aux j hj).2'),
    ],
    'ToppPoint': [
        ('obtain ⟨r,s⟩ := ex.2 (m p) (m q) c h', 'obtain ⟨r,s⟩ := ex.bothEnds (m p) (m q) c h'),
        ('have both := edge.2 (m a) (m b) hx op', 'have both := edge.bothEnds (m a) (m b) hx op'),
        ('(C.meet i l).2 (vertex p) (vertex q)', '(C.meet i l).bothEnds (vertex p) (vertex q)'),
        ('have inT := sf.2 common.1.2 common.2.2 xt h', 'have inT := sf.bothEnds common.1.2 common.2.2 xt h'),
    ],

}


def update(n, s):
    for old, new in EDITS.get(n, ()):
        count = s.count(old)
        if count != 1:
            raise ValueError(f"{n}: expected exactly one {old!r}, saw {count}")
        s = s.replace(old, new)
    return s
