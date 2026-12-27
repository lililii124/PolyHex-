import TileT1Skin
import TileBoundary

/-! Every boundary triangle of T1 has a facet witness, in both directions. -/
namespace PolyHex.TileCert.T1
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def patch31 : List (List Point) := [p8,p15,p12] :: []
private theorem edge31 : Exposed parent rest temp patch31 :=
  exposedInner (tri := [p8,p15,p12]) (D := []) t25 25 0
    t41 15 (by rfl) (by rfl) (by rfl) (by rfl) exposedNil
private def patch30 : List (List Point) := [p8,p11,p15] :: patch31
private theorem edge30 : Exposed parent rest temp patch30 :=
  exposedInner (tri := [p8,p11,p15]) (D := patch31) t23 23 1
    t40 14 (by rfl) (by rfl) (by rfl) (by rfl) edge31
private def patch29 : List (List Point) := [p10,p15,p14] :: patch30
private theorem edge29 : Exposed parent rest temp patch29 :=
  exposedInner (tri := [p10,p15,p14]) (D := patch30) t15 15 1
    t39 13 (by rfl) (by rfl) (by rfl) (by rfl) edge30
private def patch28 : List (List Point) := [p10,p11,p15] :: patch29
private theorem edge28 : Exposed parent rest temp patch28 :=
  exposedInner (tri := [p10,p11,p15]) (D := patch29) t14 14 0
    t38 12 (by rfl) (by rfl) (by rfl) (by rfl) edge29
private def patch27 : List (List Point) := [p10,p13,p14] :: patch28
private theorem edge27 : Exposed parent rest temp patch27 :=
  exposedInner (tri := [p10,p13,p14]) (D := patch28) t8 8 1
    t37 11 (by rfl) (by rfl) (by rfl) (by rfl) edge28
private def patch26 : List (List Point) := [p10,p9,p13] :: patch27
private theorem edge26 : Exposed parent rest temp patch26 :=
  exposedInner (tri := [p10,p9,p13]) (D := patch27) t7 7 0
    t36 10 (by rfl) (by rfl) (by rfl) (by rfl) edge27
private def patch25 : List (List Point) := [p8,p13,p12] :: patch26
private theorem edge25 : Exposed parent rest temp patch25 :=
  exposedInner (tri := [p8,p13,p12]) (D := patch26) t24 24 1
    t35 9 (by rfl) (by rfl) (by rfl) (by rfl) edge26
private def patch24 : List (List Point) := [p8,p9,p13] :: patch25
private theorem edge24 : Exposed parent rest temp patch24 :=
  exposedInner (tri := [p8,p9,p13]) (D := patch25) t22 22 0
    t34 8 (by rfl) (by rfl) (by rfl) (by rfl) edge25
private def patch23 : List (List Point) := [p4,p15,p12] :: patch24
private theorem edge23 : Exposed parent rest temp patch23 :=
  exposedInner (tri := [p4,p15,p12]) (D := patch24) t21 21 1
    t33 7 (by rfl) (by rfl) (by rfl) (by rfl) edge24
private def patch22 : List (List Point) := [p4,p7,p15] :: patch23
private theorem edge22 : Exposed parent rest temp patch22 :=
  exposedInner (tri := [p4,p7,p15]) (D := patch23) t19 19 0
    t32 6 (by rfl) (by rfl) (by rfl) (by rfl) edge23
private def patch21 : List (List Point) := [p6,p15,p14] :: patch22
private theorem edge21 : Exposed parent rest temp patch21 :=
  exposedInner (tri := [p6,p15,p14]) (D := patch22) t13 13 0
    t31 5 (by rfl) (by rfl) (by rfl) (by rfl) edge22
private def patch20 : List (List Point) := [p6,p7,p15] :: patch21
private theorem edge20 : Exposed parent rest temp patch20 :=
  exposedInner (tri := [p6,p7,p15]) (D := patch21) t12 12 1
    t30 4 (by rfl) (by rfl) (by rfl) (by rfl) edge21
private def patch19 : List (List Point) := [p6,p13,p14] :: patch20
private theorem edge19 : Exposed parent rest temp patch19 :=
  exposedInner (tri := [p6,p13,p14]) (D := patch20) t6 6 0
    t29 3 (by rfl) (by rfl) (by rfl) (by rfl) edge20
private def patch18 : List (List Point) := [p6,p5,p13] :: patch19
private theorem edge18 : Exposed parent rest temp patch18 :=
  exposedInner (tri := [p6,p5,p13]) (D := patch19) t5 5 1
    t28 2 (by rfl) (by rfl) (by rfl) (by rfl) edge19
private def patch17 : List (List Point) := [p4,p13,p12] :: patch18
private theorem edge17 : Exposed parent rest temp patch17 :=
  exposedInner (tri := [p4,p13,p12]) (D := patch18) t20 20 0
    t27 1 (by rfl) (by rfl) (by rfl) (by rfl) edge18
private def patch16 : List (List Point) := [p4,p5,p13] :: patch17
private theorem edge16 : Exposed parent rest temp patch16 :=
  exposedInner (tri := [p4,p5,p13]) (D := patch17) t18 18 1
    t26 0 (by rfl) (by rfl) (by rfl) (by rfl) edge17
private def patch15 : List (List Point) := [p1,p11,p10] :: patch16
private theorem edge15 : Exposed parent rest temp patch15 :=
  exposedOuter (tri := [p1,p11,p10]) (D := patch16) t14 14 3
    ⟨⟨0,1,0⟩,0⟩ (by rfl) (by rfl) (by rfl) edge16
private def patch14 : List (List Point) := [p0,p10,p9] :: patch15
private theorem edge14 : Exposed parent rest temp patch14 :=
  exposedOuter (tri := [p0,p10,p9]) (D := patch15) t7 7 3
    ⟨⟨0,1,0⟩,0⟩ (by rfl) (by rfl) (by rfl) edge15
private def patch13 : List (List Point) := [p3,p8,p11] :: patch14
private theorem edge13 : Exposed parent rest temp patch13 :=
  exposedOuter (tri := [p3,p8,p11]) (D := patch14) t23 23 3
    ⟨⟨0,1,0⟩,0⟩ (by rfl) (by rfl) (by rfl) edge14
private def patch12 : List (List Point) := [p3,p9,p8] :: patch13
private theorem edge12 : Exposed parent rest temp patch12 :=
  exposedOuter (tri := [p3,p9,p8]) (D := patch13) t22 22 3
    ⟨⟨0,1,0⟩,0⟩ (by rfl) (by rfl) (by rfl) edge13
private def patch11 : List (List Point) := [p1,p3,p11] :: patch12
private theorem edge11 : Exposed parent rest temp patch11 :=
  exposedOuter (tri := [p1,p3,p11]) (D := patch12) t11 11 3
    ⟨⟨0,1,0⟩,0⟩ (by rfl) (by rfl) (by rfl) edge12
private def patch10 : List (List Point) := [p0,p1,p10] :: patch11
private theorem edge10 : Exposed parent rest temp patch10 :=
  exposedOuter (tri := [p0,p1,p10]) (D := patch11) t1 1 3
    ⟨⟨0,1,0⟩,0⟩ (by rfl) (by rfl) (by rfl) edge11
private def patch9 : List (List Point) := [p3,p0,p9] :: patch10
private theorem edge9 : Exposed parent rest temp patch9 :=
  exposedOuter (tri := [p3,p0,p9]) (D := patch10) t4 4 3
    ⟨⟨0,1,0⟩,0⟩ (by rfl) (by rfl) (by rfl) edge10
private def patch8 : List (List Point) := [p1,p7,p6] :: patch9
private theorem edge8 : Exposed parent rest temp patch8 :=
  exposedOuter (tri := [p1,p7,p6]) (D := patch9) t12 12 3
    ⟨⟨0,0,1⟩,0⟩ (by rfl) (by rfl) (by rfl) edge9
private def patch7 : List (List Point) := [p0,p6,p5] :: patch8
private theorem edge7 : Exposed parent rest temp patch7 :=
  exposedOuter (tri := [p0,p6,p5]) (D := patch8) t5 5 3
    ⟨⟨0,0,1⟩,0⟩ (by rfl) (by rfl) (by rfl) edge8
private def patch6 : List (List Point) := [p2,p4,p7] :: patch7
private theorem edge6 : Exposed parent rest temp patch6 :=
  exposedOuter (tri := [p2,p4,p7]) (D := patch7) t19 19 3
    ⟨⟨0,0,1⟩,0⟩ (by rfl) (by rfl) (by rfl) edge7
private def patch5 : List (List Point) := [p2,p5,p4] :: patch6
private theorem edge5 : Exposed parent rest temp patch5 :=
  exposedOuter (tri := [p2,p5,p4]) (D := patch6) t18 18 3
    ⟨⟨0,0,1⟩,0⟩ (by rfl) (by rfl) (by rfl) edge6
private def patch4 : List (List Point) := [p1,p2,p7] :: patch5
private theorem edge4 : Exposed parent rest temp patch4 :=
  exposedOuter (tri := [p1,p2,p7]) (D := patch5) t10 10 3
    ⟨⟨0,0,1⟩,0⟩ (by rfl) (by rfl) (by rfl) edge5
private def patch3 : List (List Point) := [p0,p1,p6] :: patch4
private theorem edge3 : Exposed parent rest temp patch3 :=
  exposedOuter (tri := [p0,p1,p6]) (D := patch4) t0 0 3
    ⟨⟨0,0,1⟩,0⟩ (by rfl) (by rfl) (by rfl) edge4
private def patch2 : List (List Point) := [p2,p0,p5] :: patch3
private theorem edge2 : Exposed parent rest temp patch2 :=
  exposedOuter (tri := [p2,p0,p5]) (D := patch3) t3 3 3
    ⟨⟨0,0,1⟩,0⟩ (by rfl) (by rfl) (by rfl) edge3
private def patch1 : List (List Point) := [p1,p2,p3] :: patch2
private theorem edge1 : Exposed parent rest temp patch1 :=
  exposedOuter (tri := [p1,p2,p3]) (D := patch2) t9 9 3
    ⟨⟨-1,-1,-1⟩,-36⟩ (by rfl) (by rfl) (by rfl) edge2
private def patch0 : List (List Point) := [p0,p2,p3] :: patch1
private theorem edge0 : Exposed parent rest temp patch0 :=
  exposedOuter (tri := [p0,p2,p3]) (D := patch1) t2 2 3
    ⟨⟨1,0,0⟩,0⟩ (by rfl) (by rfl) (by rfl) edge1

theorem exposed : Exposed parent rest temp skin := edge0

private def keep25 : List Block := t25 :: []
private theorem check25 : Linked rest skin keep25 :=
  linkCons (a := t25) (xs := []) ![(true,31),(false,17),(false,23),(false,24)] (by rfl) linkNil
private def keep24 : List Block := t24 :: keep25
private theorem check24 : Linked rest skin keep24 :=
  linkCons (a := t24) (xs := keep25) ![(false,16),(true,25),(false,22),(false,25)] (by rfl) check25
private def keep23 : List Block := t23 :: keep24
private theorem check23 : Linked rest skin keep23 :=
  linkCons (a := t23) (xs := keep24) ![(false,11),(true,30),(false,25),(true,13)] (by rfl) check24
private def keep22 : List Block := t22 :: keep23
private theorem check22 : Linked rest skin keep22 :=
  linkCons (a := t22) (xs := keep23) ![(true,24),(false,4),(false,24),(true,12)] (by rfl) check23
private def keep21 : List Block := t21 :: keep22
private theorem check21 : Linked rest skin keep21 :=
  linkCons (a := t21) (xs := keep22) ![(false,17),(true,23),(false,19),(false,20)] (by rfl) check22
private def keep20 : List Block := t20 :: keep21
private theorem check20 : Linked rest skin keep20 :=
  linkCons (a := t20) (xs := keep21) ![(true,17),(false,16),(false,18),(false,21)] (by rfl) check21
private def keep19 : List Block := t19 :: keep20
private theorem check19 : Linked rest skin keep19 :=
  linkCons (a := t19) (xs := keep20) ![(true,22),(false,10),(false,21),(true,6)] (by rfl) check20
private def keep18 : List Block := t18 :: keep19
private theorem check18 : Linked rest skin keep18 :=
  linkCons (a := t18) (xs := keep19) ![(false,3),(true,16),(false,20),(true,5)] (by rfl) check19
private def keep17 : List Block := t17 :: keep18
private theorem check17 : Linked rest skin keep17 :=
  linkCons (a := t17) (xs := keep18) ![(false,25),(false,21),(false,9),(false,16)] (by rfl) check18
private def keep16 : List Block := t16 :: keep17
private theorem check16 : Linked rest skin keep16 :=
  linkCons (a := t16) (xs := keep17) ![(false,20),(false,24),(false,2),(false,17)] (by rfl) check17
private def keep15 : List Block := t15 :: keep16
private theorem check15 : Linked rest skin keep15 :=
  linkCons (a := t15) (xs := keep16) ![(false,13),(true,29),(false,14),(false,1)] (by rfl) check16
private def keep14 : List Block := t14 :: keep15
private theorem check14 : Linked rest skin keep14 :=
  linkCons (a := t14) (xs := keep15) ![(true,28),(false,11),(false,15),(true,15)] (by rfl) check15
private def keep13 : List Block := t13 :: keep14
private theorem check13 : Linked rest skin keep13 :=
  linkCons (a := t13) (xs := keep14) ![(true,21),(false,15),(false,12),(false,0)] (by rfl) check14
private def keep12 : List Block := t12 :: keep13
private theorem check12 : Linked rest skin keep12 :=
  linkCons (a := t12) (xs := keep13) ![(false,10),(true,20),(false,13),(true,8)] (by rfl) check13
private def keep11 : List Block := t11 :: keep12
private theorem check11 : Linked rest skin keep11 :=
  linkCons (a := t11) (xs := keep12) ![(false,14),(false,23),(false,9),(true,11)] (by rfl) check12
private def keep10 : List Block := t10 :: keep11
private theorem check10 : Linked rest skin keep10 :=
  linkCons (a := t10) (xs := keep11) ![(false,19),(false,12),(false,9),(true,4)] (by rfl) check11
private def keep9 : List Block := t9 :: keep10
private theorem check9 : Linked rest skin keep9 :=
  linkCons (a := t9) (xs := keep10) ![(false,11),(false,17),(false,10),(true,1)] (by rfl) check10
private def keep8 : List Block := t8 :: keep9
private theorem check8 : Linked rest skin keep8 :=
  linkCons (a := t8) (xs := keep9) ![(false,6),(true,27),(false,1),(false,7)] (by rfl) check9
private def keep7 : List Block := t7 :: keep8
private theorem check7 : Linked rest skin keep7 :=
  linkCons (a := t7) (xs := keep8) ![(true,26),(false,8),(false,4),(true,14)] (by rfl) check8
private def keep6 : List Block := t6 :: keep7
private theorem check6 : Linked rest skin keep6 :=
  linkCons (a := t6) (xs := keep7) ![(true,19),(false,8),(false,0),(false,5)] (by rfl) check7
private def keep5 : List Block := t5 :: keep6
private theorem check5 : Linked rest skin keep5 :=
  linkCons (a := t5) (xs := keep6) ![(false,6),(true,18),(false,3),(true,7)] (by rfl) check6
private def keep4 : List Block := t4 :: keep5
private theorem check4 : Linked rest skin keep4 :=
  linkCons (a := t4) (xs := keep5) ![(false,22),(false,7),(false,2),(true,9)] (by rfl) check5
private def keep3 : List Block := t3 :: keep4
private theorem check3 : Linked rest skin keep3 :=
  linkCons (a := t3) (xs := keep4) ![(false,5),(false,18),(false,2),(true,2)] (by rfl) check4
private def keep2 : List Block := t2 :: keep3
private theorem check2 : Linked rest skin keep2 :=
  linkCons (a := t2) (xs := keep3) ![(false,16),(false,4),(false,3),(true,0)] (by rfl) check3
private def keep1 : List Block := t1 :: keep2
private theorem check1 : Linked rest skin keep1 :=
  linkCons (a := t1) (xs := keep2) ![(false,8),(false,15),(false,0),(true,10)] (by rfl) check2
private def keep0 : List Block := t0 :: keep1
private theorem check0 : Linked rest skin keep0 :=
  linkCons (a := t0) (xs := keep1) ![(false,13),(false,6),(false,1),(true,3)] (by rfl) check1

theorem linked : Linked rest skin rest := check0

#print axioms exposed
#print axioms linked
end PolyHex.TileCert.T1
