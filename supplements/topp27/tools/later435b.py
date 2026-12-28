"""Proof-only Lean 4.35 adjustments for the ninth through twentieth units.

The left endpoint is sufficient when constructing IsExtreme. Use bothEnds
or right_mem_of_mem_openSegment when consuming a previously proven face
condition. mem_extremePoints.mp exposes both equalities with explicit endpoints.
"""

EDITS = {
    'CapInterior': [
        ('(ex.2 hy hw he line).1', 'ex.2 hy hw he line'),
        ('(ex.2 (sub hy) (sub hw) he line).1', 'ex.2 (sub hy) (sub hw) he line'),
    ],
    'LiftFaces': [
        ("""  refine ⟨⟨hx,show f x ≤ g x from le_of_not_gt ?_⟩,hy,show f y ≤ g y from le_of_not_gt ?_⟩
  · intro a
    exact not_le_of_gt (strict_mix a (p.dominates q y hy) seg) hz.2
  · intro a
    rw [openSegment_symm] at seg
    exact not_le_of_gt (strict_mix a (p.dominates q x hx) seg) hz.2""",
         """  refine ⟨hx,show f x ≤ g x from le_of_not_gt ?_⟩
  intro a
  exact not_le_of_gt (strict_mix a (p.dominates q y hy) seg) hz.2"""),
    ],
    'CleanGrid': [
        ('(t.trace i (f,b)).2 hx hy', '(t.trace i (f,b)).bothEnds hx hy'),
        ('exact ex.2 (halfQuad_subset _ _ _ cx.2)', 'exact ex.bothEnds (halfQuad_subset _ _ _ cx.2)'),
        ("""  obtain ⟨a,b⟩ := point.elim (both false) (both true)
  exact ⟨⟨hx,a⟩,⟨hy,b⟩⟩""",
         """  exact ⟨hx,(point.elim (both false) (both true)).1⟩"""),
        ('(t.edge_trace i j).2 hx hy', '(t.edge_trace i j).bothEnds hx hy'),
        ("""    exact ne.symm ((segment_endpoint _ _).2
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) openHit).2""",
         """    exact ne.symm ((mem_extremePoints.mp (segment_endpoint _ _)).2
      _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _) openHit).2"""),
        ("""    exact ne ((segment_endpoint _ _).2
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) openHit).2""",
         """    exact ne ((mem_extremePoints.mp (segment_endpoint _ _)).2
      _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _) openHit).2"""),
    ],
    'InitialGrid': [
        ('exact ⟨⟨hx,a.1.2⟩,hy,a.2.2⟩', 'exact ⟨hx,a.2⟩'),
    ],
    'PatchContact': [
        ('(meet i j).2 hx hy', '(meet i j).bothEnds hx hy'),
        ('obtain ⟨xb,yb⟩ := tj.2', 'have xb := tj.2'),
        ('exact ⟨⟨hx,cB.1 xb⟩,⟨hy,cB.1 yb⟩⟩', 'exact ⟨hx,cB.1 xb⟩'),
        ('obtain ⟨xb,yb⟩ := cB.2', 'obtain ⟨xb,yb⟩ := cB.bothEnds'),
        ('obtain ⟨xi,yi⟩ := (meet j i).2', 'have xi := (meet j i).2'),
        ('exact ⟨⟨hx,xi.2⟩,⟨hy,yi.2⟩⟩', 'exact ⟨hx,xi.2⟩'),
        ('obtain ⟨xc,yc⟩ := ac.2', 'have xc := ac.2'),
        ('exact ⟨⟨hx,xc.2⟩,⟨hy,yc.2⟩⟩', 'exact ⟨hx,xc.2⟩'),
        ('obtain ⟨xa,ya⟩ := ca.2', 'obtain ⟨xa,ya⟩ := ca.bothEnds'),
        ('obtain ⟨xb,yb⟩ := f.2', 'have xb := f.2'),
        ('exact ⟨⟨xb,hx⟩,⟨yb,hy⟩⟩', 'exact ⟨xb,hx⟩'),
    ],
    'HalfTemplate': [
        ('obtain ⟨u, w⟩ := h.2 hx hy hz line', 'have u := h.2 hx hy hz line'),
        ('exact ⟨mem_image_of_mem _ u, mem_image_of_mem _ w⟩', 'exact mem_image_of_mem _ u'),
    ],
    'IncidentQuad': [
        ('(Q.meet f g).2 ((Q.quad f).corners i).1', '(Q.meet f g).bothEnds ((Q.quad f).corners i).1'),
    ],
    'InsertMeet': [
        ('(ba.2 b bt ⟨cv.openSegment_subset b bt seg,ef.1 fs⟩ seg).2.2',
         '(ba.right_mem_of_mem_openSegment b bt ⟨cv.openSegment_subset b bt seg,ef.1 fs⟩ seg).2'),
        ("out (ef.2 a at' fs seg).1", "out (ef.2 a at' fs seg)"),
        ('(ba.2 b (eg.1 yg) ⟨hit,xa⟩ line).1.2', '(ba.2 b (eg.1 yg) ⟨hit,xa⟩ line).2'),
    ],
    'StarSurface': [
        ('((t.contact j i).2 hv hy ⟨xj,ex.1 hx⟩ seg).2.2',
         '((t.contact j i).right_mem_of_mem_openSegment hv hy ⟨xj,ex.1 hx⟩ seg).2'),
        ('(ex.2 vi yi hx seg).1', 'ex.2 vi yi hx seg'),
    ],
    'StarVisibility': [
        ('(t.contact i j).2 hv hb ⟨inside,hy⟩ seg', '(t.contact i j).bothEnds hv hb ⟨inside,hy⟩ seg'),
    ],
    'BeltHex': [
        ('open Set HexSupport Prescribed\n', 'open Set HexSupport Prescribed Module\n'),
    ],
    'VisibleLower': [
        ('(b.contact a).2 (eq.symm.subset', '(b.contact a).bothEnds (eq.symm.subset'),
    ],
    'BoundaryQuadContact': [
        ('extreme.2 (ex.1 hx) (ex.1 hy) between',
         '(mem_extremePoints.mp extreme).2 x (ex.1 hx) y (ex.1 hy) between'),
    ],
    'DiagonalCenter': [
        ('ex.2 ((Q.quad f).corners _).1 ((Q.quad f).corners _).1 hit openHit',
         'ex.bothEnds ((Q.quad f).corners _).1 ((Q.quad f).corners _).1 hit openHit'),
        ('ex.2 ((Q.quad f).corners _).1 ((Q.quad f).corners _).1 (Q.diag_open diag f)',
         '(mem_extremePoints.mp ex).2 _ ((Q.quad f).corners _).1 _ ((Q.quad f).corners _).1 (Q.diag_open diag f)'),
    ],
    'BeltContact': [
        ("obtain ⟨a',b'⟩ := h.2 hx hy hz line", "have a' := h.2 hx hy hz line"),
        ("exact ⟨mem_image_of_mem _ a',mem_image_of_mem _ b'⟩", "exact mem_image_of_mem _ a'"),
        ('obtain ⟨vt,wt⟩ := ex.2 hv hw hu', 'have vt := ex.2 hv hw hu'),
        ('obtain ⟨xd,yd⟩ := cut.2 ht hs atD', 'have xd := cut.2 ht hs atD'),
        ('exact ⟨⟨v,vt,t,xd,ev⟩,w,wt,s,yd,ew⟩', 'exact ⟨v,vt,t,xd,ev⟩'),
    ],
    'DiagonalEdge': [
        ('(t.trace_other i (f,false)).2 (sub (left_mem_segment',
         '(t.trace_other i (f,false)).bothEnds (sub (left_mem_segment'),
    ],
    'HalfTemplateTrace': [
        ('obtain ⟨u,v⟩ := (side_extreme a b).2', 'have u := (side_extreme a b).2'),
        ('exact ⟨⟨hx,u⟩,⟨hy,v⟩⟩', 'exact ⟨hx,u⟩'),
    ],
    'RadialSection': [
        ('exact ⟨⟨hx,zero.1⟩,hy,zero.2⟩', 'exact ⟨hx,zero.1⟩'),
        ('obtain ⟨ev,ew⟩ := ex.2', 'have ev := ex.2'),
        ('exact ⟨mem_image_of_mem _ ev,mem_image_of_mem _ ew⟩', 'exact mem_image_of_mem _ ev'),
    ],
    'RadialCaps': [
        ('obtain ⟨l,r⟩ := h.2 hx hy hz hw', 'have l := h.2 hx hy hz hw'),
        ('exact ⟨mem_image_of_mem f l,mem_image_of_mem f r⟩', 'exact mem_image_of_mem f l'),
    ],
    'ExtractFan': [
        ('obtain ⟨a,b⟩ := h.2 hx hy ⟨hz.1,hz.2.1⟩ line', 'have a := h.2 hx hy ⟨hz.1,hz.2.1⟩ line'),
        ('exact ⟨⟨hx,a.2,hx.2⟩,hy,b.2,hy.2⟩', 'exact ⟨hx,a.2,hx.2⟩'),
    ],
    'BeltFaces': [
        ("""  exact ⟨⟨hx,mul_left_cancel₀ ha.ne' (le_antisymm (by linarith only [hz,eq,by']) ax)⟩,
    ⟨hy,mul_left_cancel₀ hb.ne' (le_antisymm (by linarith only [hz,eq,ax]) by')⟩⟩""",
         """  exact ⟨hx,mul_left_cancel₀ ha.ne' (le_antisymm (by linarith only [hz,eq,by']) ax)⟩"""),
        *[('(mul_le_mul_left P.pos).mp (by linarith only [' + letter + ',eq])',
           '(mul_le_mul_iff_right₀ P.pos).mp (by linarith only [' + letter + ',eq])')
          for letter in 'abcd'],
    ],

}


def update(n, s):
    for old, new in EDITS.get(n, ()):
        count = s.count(old)
        if count != 1:
            raise ValueError(f"{n}: expected exactly one {old!r}, saw {count}")
        s = s.replace(old, new)
    return s
