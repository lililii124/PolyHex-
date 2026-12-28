"""Proof-only changes for the isolated Lean 4.35 port."""
def change(s,a,b):
 if a not in s: raise ValueError(a)
 return s.replace(a,b)
def update(n,s):
 if n=='Stellar': s=change(s,'exact hi.not_le h','exact not_le_of_gt hi h')
 if n=='StellarMap':
  s=change(s,'namespace PolyHex.StellarMap','''/-- Mathlib now stores the left endpoint. Symmetry gives the other one. -/
theorem IsExtreme.bothEnds {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : Set E} (h : IsExtreme ℝ A B) {x y z : E}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B) (e : z ∈ openSegment ℝ x y) :
    x ∈ B ∧ y ∈ B :=
  ⟨h.left_mem_of_mem_openSegment hx hy hz e, h.right_mem_of_mem_openSegment hx hy hz e⟩

namespace PolyHex.StellarMap''')
  s=change(s,'obtain ⟨tx, ty⟩ := ex.2','have tx := ex.2')
  s=change(s,'exact ⟨⟨x,tx,rfl⟩, ⟨y,ty,rfl⟩⟩','exact ⟨x,tx,rfl⟩')
 if n=='CubicalAssembly':
  s='import StellarMap\n'+s
  s=change(s,'refine ⟨left_mem_segment ℝ x y, ?_⟩','apply mem_extremePoints.mpr\n  refine ⟨left_mem_segment ℝ x y, ?_⟩')
  s=change(s,'(m.meet i j).2 (ex.1','(m.meet i j).bothEnds (ex.1')
  s=change(s,'((m.cell j).extreme u).2','(mem_extremePoints.mp ((m.cell j).extreme u)).2')
 if n=='Projection':
  s=change(s,'obtain ⟨ha,hb⟩ := he.2','have ha := he.2')
  s=change(s,'exact ⟨(hi.mem_image_iff ht hx).mp ha, (hi.mem_image_iff ht hy).mp hb⟩','exact (hi.mem_image_iff ht hx).mp ha')
  s=change(s,'exact ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩','exact mem_image_of_mem _ ha')
  s=change(s,'(mul_lt_mul_left hd :','(mul_lt_mul_iff_right₀ hd :')
 if n=='CubicalAssembly':
  s=change(s,'    (ex.1 (left_mem_segment ℝ x y)) (ex.1 (right_mem_segment ℝ x y)) hz','    x (ex.1 (left_mem_segment ℝ x y)) y (ex.1 (right_mem_segment ℝ x y)) hz')
 if n=='LocalSplit':
  s=change(s,'(pos ha s).not_le gap','not_le_of_gt (pos ha s) gap')
 if n=='Frame':
  s=change(s,'open Set\n','open Set Module\n')
  s=change(s,'  simp only [hz, zero_mul, add_zero] at hx\n','')
 if n=='ProjectionMesh':
  s=s.replace('.isCompact_convexHull\n','.isCompact_convexHull (𝕜 := ℝ)\n').replace('.isClosed_convexHull\n','.isClosed_convexHull (𝕜 := ℝ)\n')
  s=change(s,'    rw [mapCell_body, mapCell_body, ← image_inter hi (m.subset i) (m.subset j)]',"""    change IsExtreme ℝ (F M '' (m.cell i).body) ((F M '' (m.cell i).body) ∩ (F M '' (m.cell j).body))
    rw [← image_inter hi (m.subset i) (m.subset j)]""")
 if n=='Oriented':s=change(s,'List.not_mem_nil p (cover p hp h)','List.not_mem_nil (cover p hp h)')
 s=s.replace('List.mem_cons_self _ _','List.mem_cons_self')
 from later435 import update as later
 s=later(n,s)
 from later435b import update as middle
 from hull435 import update as hull
 s=hull(n,middle(n,s))
 if n in {'Rational','Center'}:s=change(s,'    rw [← Finset.sum_div,','    simp only [div_eq_mul_inv, ← Finset.sum_mul]\n    rw [← div_eq_mul_inv,')
 from later435c import update as last
 s=last(n,s)
 if n=='PlaneCut':s=change(s,'  dsimp only at combine\n','')
 s=s.replace('.not_mem_affineSpan_diff ','.notMem_affineSpan_sdiff ').replace('AffineIndependent.affineIndependent_of_not_mem_span','AffineIndependent.affineIndependent_of_notMem_span')
 if n=='FacetGeometry':
  s=change(s,'finite.exists_maximal_wrt id A','Set.Finite.exists_maximal (s := A) finite')
  s=change(s,'hi T ⟨hT,hF.2.trans sub⟩ sub','Subset.antisymm sub (hi ⟨hT,hF.2.trans sub⟩ sub)')
 if n=='HullVertices':s=change(s,'(cell_extreme L d s j).2 (sub hx)','(cell_extreme L d s j).bothEnds (sub hx)')
 if n=='LowerHull':
  s=change(s,'Set.Finite.exists_maximal_wrt id F','Set.Finite.exists_maximal (s := F)')
  s=change(s,'maximal _ hit inc','Subset.antisymm inc (maximal hit inc)')
 if n=='FlagPurity':s=change(s,'fin.induction_on (C := fun t => Dense (⋃ i ∈ t, V i)ᶜ) ?_ ?_', 'Set.Finite.induction_on (motive := fun t _ => Dense (⋃ i ∈ t, V i)ᶜ) s fin ?_ ?_')
 if n in ('GlobalSeparator','SharedCap','TerminalCap'):
  s=change(s,'(continuous_id.sub continuous_const).const_smul _','(continuous_id.fun_sub continuous_const).fun_const_smul _')
 if n=='CubePosetWalk':
  s=change(s,"""    exact ⟨⟨hx,mul_left_cancel₀ ha.ne' (le_antisymm (by linarith only [r,hz,mass]) l)⟩,
      ⟨hy,mul_left_cancel₀ hb.ne' (le_antisymm (by linarith only [l,hz,mass]) r)⟩⟩""",
   """    exact ⟨hx,mul_left_cancel₀ ha.ne' (le_antisymm (by linarith only [r,hz,mass]) l)⟩""")
 if n=='TurnRoof':s=change(s,'add_lt_add_left (mul_lt_mul_of_pos_left hw hb) _','add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hw hb)')
 if n=='GenericHeight':
  s=change(s,'fin.induction_on (C:=fun A =>','Set.Finite.induction_on (motive := fun A _ =>')
  s=change(s,'test i h}) ?_ ?_ good','test i h}) A fin ?_ ?_ good')
 if n=='ThinBarrier':
  s=change(s,'fin.induction_on (C:=fun M =>','Set.Finite.induction_on (motive := fun M _ =>')
  s=change(s,'Dense (shadow a M)ᶜ) ?_ ?_ col','Dense (shadow a M)ᶜ) L fin ?_ ?_ col')
 if n=='TreeParity':
  s=change(s,'(toFinite L).induction_on (C:=fun M =>','Set.Finite.induction_on (motive := fun M _ =>')
  s=change(s,'M.ncard else 0)) % 2) ?_ ?_','M.ncard else 0)) % 2) L (toFinite L) ?_ ?_')
 if n=='PlanarSides':
  s=change(s,'/-- A diameter pair',"""private theorem dist_split {x y z : X} (e : Wbtw ℝ x y z) :
    dist x y + dist y z = dist x z := by
  obtain ⟨a,b,ha,hb,total,rfl⟩ := e.mem_segment
  have lo : x - (a • x + b • z) = b • (x - z) := by
    rw [show a = 1 - b by linarith,sub_smul,one_smul,smul_sub]
    abel
  have hi : a • x + b • z - z = a • (x - z) := by
    rw [show b = 1 - a by linarith,sub_smul,one_smul,smul_sub]
    abel
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,lo,hi,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    ← add_mul,add_comm b,total,one_mul]

/-- A diameter pair""")
  s=change(s,'right.dist_add_dist','dist_split right')
  s=change(s,'left.dist_add_dist','dist_split left')
 if n=='FacetTransport':s=change(s,'ncard_diff_singleton_of_mem (mem_range_self i) (finite_range v)','ncard_sdiff_singleton_of_mem (mem_range_self i)')
 if n=='PeakCount':s=change(s,'ncard_diff_singleton_of_mem (r.cone_apex i j ha eq) (finite_range _)','ncard_sdiff_singleton_of_mem (r.cone_apex i j ha eq)')
 if n=='PyramidCharge':s=change(s,'ncard_diff_singleton_of_mem old fin','ncard_sdiff_singleton_of_mem old')
 if n=='TreeParity':s=change(s,'ncard_insert_of_not_mem','ncard_insert_of_notMem')
 if n=='RimHeight':s=change(s,'add_lt_add_left (mul_lt_mul_of_neg_left (strict y hy ne) neg) _','add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_neg_left (strict y hy ne) neg)')
 if n=='StarVisibility':s=change(s,'add_le_add_right (mul_le_mul_of_nonneg_left','add_le_add_left (mul_le_mul_of_nonneg_left')
 if n=='CellCount':s=change(s,'v::ws, .cons (fun x hx => ne x (keep x hx).1) nd','v::ws, List.Pairwise.cons (fun x hx => ne x (keep x hx).1) nd')
 if n=='Routing':s=change(s,'    rw [Nat.add_assoc]\n    exact Nat.le_refl _','    exact (Nat.add_assoc _ _ _).le')
 if n=='FaceDuality':s=change(s,'simp [sum_apply, Pi.single_apply, mul_ite]','simp [Finset.sum_apply, Pi.single_apply, mul_ite]')
 if n=='CubeDomain':s='import Mathlib.Analysis.Convex.PathConnected\n'+s
 if n in ('PerturbHeight','Puncture','PyramidCharge'):s=change(s,'.diff _)', '.sdiff)')
 if n=='RadialLayers':
  s=change(s,'  rw [solidB,Radial.solid_','  erw [solidB,Radial.solid_')
  s=change(s,'  rw [← solidB_top P g i face up','  erw [← solidB_top P g i face up')
 if n=='RadialLayers':
  s=change(s,'    Radial.solid_body,Radial.solid_top]',"""    Radial.solid_body]
  refine congrArg (fun Z : Set X => convexHull ℝ (((solidA P g i face).face 5).body ∪ Z)) ?_
  symm
  exact Radial.solid_top _ _ _ _ _ _ _ _ _ _ _""")
 if n in ('TilePyrShapes','TileRings','TileSides'):
  for f in (['g'] if n=='TilePyrShapes' else (['p','f'] if n=='TileRings' else ['p'])):
   s=change(s,'Set.ext (List.mem_ofFn '+f+')','Set.ext (fun _ => by simp only [mem_setOf_eq,List.mem_ofFn,mem_range])')
 if n=='AllPeaks':
  s=change(s,'Function.update_noteq','Function.update_of_ne')
  s=change(s,'Function.update_same','Function.update_self')
  s=change(s,'Finset.card_insert_of_not_mem','Finset.card_insert_of_notMem')
 if n=='LocalRest':s=change(s,'eq_empty_of_forall_not_mem','eq_empty_of_forall_notMem')
 if n=='RationalSlide':s=change(s,'Homeomorph.homeomorphOfContinuousClosed','Equiv.toHomeomorphOfContinuousClosed')
 if n=='SideRational':
  s=change(s,"""  have eq : (solidB P g i face up).cell.corner u =
      HexSupport.stack ((solidB P g i face up).face 4).v ((solidB P g i face up).face 5).v u := by
    rw [solidB,Radial.solid_corner,Radial.solid_bottom_order,Radial.solid_top_order]
  rw [eq,solidB_lower,funext (solidA_upper P g i face),funext (solidB_upper P g i face up)]""",
   """  change HexSupport.stack ((solidA P g i face).face 5).v
    (Radial.q ((solidA P g i face).face 5) (flat (0,-P.η)) (ratioB P g)) u = _
  rw [funext (radial_mirror P g i face up),funext (solidA_upper P g i face)]""")
 if n=='VisibleLower':
  s=change(s,'  simpa only [vsub_eq_sub,vadd_eq_add,Cone.ray,','  change x ∈ affineSpan ℝ P.tips\n  simpa only [vsub_eq_sub,vadd_eq_add,Cone.ray,')
 if n=='TileMesh':s=change(s,'List.mem_cons_self a bs','List.mem_cons_self')
 if n=='SingularChains':s=change(s,'.restrict (extend σ)', '.domRestrict (extend σ)')
 if n in ('SingularChains','SingularEvaluation','SingularHomology'):
  s=change(s,'| h0 =>','| zero =>')
  s=change(s,'| ha ','| single_add ')
 if n=='RadialCaps':s=change(s,'  dsimp only at hm\n','')
 if n=='ToppHalf':s=change(s,'    dsimp only at mass\n','')
 if n=='TetRoute':s=change(s,'  dsimp only at eq\n','')
 if n=='ToppHalf':s=change(s,'    apply hy.2\n    simpa only [← zero','    apply hy.2\n    change y = c\n    simpa only [← zero')
 if n in ('TileSkinHigh','TileBoundary','TileWitness'):s=change(s,'List.getElem?_mem','List.mem_of_getElem?')
 if n=='WeightedHalfNodes':s=change(s,'  exact Or.inr rfl\n\ntheorem point_map','\ntheorem point_map')
 if n=='BeltFaces':s=change(s,"    field_simp [P.pos.ne']\n    exact mul_comm _ _","    rw [add_zero]\n    field_simp [P.pos.ne'] <;> ring")
 if n=='ToppChart':s=change(s,').restrict ',').domRestrict ')
 if n=='SingularHomology':s=change(s,'rw [map_add,ih,add_apply]','rw [map_add,ih,Finsupp.add_apply]')
 if n=='ToppDual':s=change(s,'(fin.diff _).isClosed','(fin.sdiff (t := {x})).isClosed')
 if n=='SingularHomology':
  s=change(s,'def boundaries (K : Set X)',"""-- Specialize the inherited group before synthesizing the quotient.
local instance cycleAdd (K : Set X) : AddCommGroup ↥(cycles K) := inferInstance

def boundaries (K : Set X)""")
 if n=='BeltRational':
  s=change(s,'  simpa only [div_add_div_same, add_self_div_two] using half.add half',
    '  simpa only [show P.η / 2 + P.η / 2 = P.η by ring] using half.add half')
 if n=='FaceTraces':
  s=change(s,'simp [replaced,ev,t]\n    rfl\n  rw [rows]', 'simp [replaced,ev,t]\n  rw [rows]')
 if n=='ParentCount':
  s=change(s,'  simp only [Cut,Sum.elim_inl,Sum.elim_inr,if_false,Finset.sum_const_zero,zero_add]\n  exact count_ones split',
   '''  refine Eq.trans ?_ ((zero_add _).trans (count_ones split))
  refine congrArg₂ Nat.add (Finset.sum_eq_zero ?_) ?_
  · intro i _
    exact if_neg (show ¬ p.Cut split (Sum.inl i) from id)
  · exact Finset.sum_congr rfl (fun _ _ => rfl)''')
 if n=='RouteConnected':
  s=change(s,'  refine (R.to_finish d).trans (ReflTransGen.symmetric (fun _ _ => R.step_symm) ?_)',
   '''  have sym : Std.Symm R.Step := ⟨fun _ _ => R.step_symm⟩
  refine (R.to_finish d).trans (Std.Symm.symm (r := ReflTransGen R.Step) _ _ ?_)''')
 if n=='ChannelLinks':
  s=change(s,'    have sym : Symmetric L := by','    have sym : Std.Symm L := by\n      constructor')
  s=change(s,'ReflTransGen.symmetric sym (reach i)','Std.Symm.symm (r := ReflTransGen L) _ _ (reach i)')
 if n=='TilePack':
  s=change(s,'List.get_mem ts i.val i.isLt','List.get_mem ts i')
 if n=='MirrorBandIncidence':
  s=change(s,'def certified (r s : Cell)', 'set_option synthInstance.maxSize 512\n\ndef certified (r s : Cell)')
 if n=='ChannelLinks':
  s=change(s,'  rcases N.link_step link with eq|step','  change ReflTransGen R.Step k.1 l.1\n  rcases N.link_step link with eq|step')
 if n=='TileSides':
  s=change(s,'simp [tetra,Point.real,TetPassage.v,Frame.referenceTetra]\n  rfl','simp [tetra,Point.real,TetPassage.v,Frame.referenceTetra]')
 if n=='MirrorBandTransfer':
  s=change(s,'  simpa only [one_div] using Scalar.one.div (PolyHex.Rational.projective r.2 h).1',
   '''  have t := Scalar.one.div (PolyHex.Rational.projective r.2 h).1
  rw [one_div] at t
  exact t''')
 if n=='PanelCycle':
  s=change(s,'import ToppPoint','import ToppPoint\nimport Mathlib.Topology.Connected.TotallyDisconnected')
  s=change(s,'    refine e.at_left.1.2.2.1.isPreconnected.infinite_of_nontrivial ?_ fin',
   '''    have sub := e.at_left.1.2.2.1.isPreconnected.isDiscrete_iff_subsingleton.mp fin.isDiscrete
    refine (Set.not_subsingleton_iff.mpr ?_) sub''')
 return s.replace('.prod_mk ','.prodMk ')
