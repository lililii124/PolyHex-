import TileP0Skin
import TileBoundary

/-! Every boundary triangle of P0 has a facet witness, in both directions. -/
namespace PolyHex.TileCert.P0
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def patch73 : List (List Point) := [p17,p36,p33] :: []
private theorem edge73 : Exposed parent rest temp patch73 :=
  exposedInner (tri := [p17,p36,p33]) (D := []) t8 8 0
    t177 75 (by rfl) (by rfl) (by rfl) (by rfl) exposedNil
private def patch72 : List (List Point) := [p17,p20,p36] :: patch73
private theorem edge72 : Exposed parent rest temp patch72 :=
  exposedInner (tri := [p17,p20,p36]) (D := patch73) t77 77 1
    t176 74 (by rfl) (by rfl) (by rfl) (by rfl) edge73
private def patch71 : List (List Point) := [p19,p36,p35] :: patch72
private theorem edge71 : Exposed parent rest temp patch71 :=
  exposedInner (tri := [p19,p36,p35]) (D := patch72) t25 25 1
    t175 73 (by rfl) (by rfl) (by rfl) (by rfl) edge72
private def patch70 : List (List Point) := [p19,p20,p36] :: patch71
private theorem edge70 : Exposed parent rest temp patch70 :=
  exposedInner (tri := [p19,p20,p36]) (D := patch71) t40 40 0
    t174 72 (by rfl) (by rfl) (by rfl) (by rfl) edge71
private def patch69 : List (List Point) := [p19,p34,p35] :: patch70
private theorem edge69 : Exposed parent rest temp patch69 :=
  exposedInner (tri := [p19,p34,p35]) (D := patch70) t99 99 0
    t173 71 (by rfl) (by rfl) (by rfl) (by rfl) edge70
private def patch68 : List (List Point) := [p19,p18,p34] :: patch69
private theorem edge68 : Exposed parent rest temp patch68 :=
  exposedInner (tri := [p19,p18,p34]) (D := patch69) t58 58 2
    t172 70 (by rfl) (by rfl) (by rfl) (by rfl) edge69
private def patch67 : List (List Point) := [p17,p34,p33] :: patch68
private theorem edge67 : Exposed parent rest temp patch67 :=
  exposedInner (tri := [p17,p34,p33]) (D := patch68) t98 98 1
    t171 69 (by rfl) (by rfl) (by rfl) (by rfl) edge68
private def patch66 : List (List Point) := [p17,p18,p34] :: patch67
private theorem edge66 : Exposed parent rest temp patch66 :=
  exposedInner (tri := [p17,p18,p34]) (D := patch67) t85 85 2
    t170 68 (by rfl) (by rfl) (by rfl) (by rfl) edge67
private def patch65 : List (List Point) := [p13,p36,p33] :: patch66
private theorem edge65 : Exposed parent rest temp patch65 :=
  exposedInner (tri := [p13,p36,p33]) (D := patch66) t34 34 3
    t169 67 (by rfl) (by rfl) (by rfl) (by rfl) edge66
private def patch64 : List (List Point) := [p13,p16,p36] :: patch65
private theorem edge64 : Exposed parent rest temp patch64 :=
  exposedInner (tri := [p13,p16,p36]) (D := patch65) t46 46 0
    t168 66 (by rfl) (by rfl) (by rfl) (by rfl) edge65
private def patch63 : List (List Point) := [p15,p36,p35] :: patch64
private theorem edge63 : Exposed parent rest temp patch63 :=
  exposedInner (tri := [p15,p36,p35]) (D := patch64) t75 75 2
    t167 65 (by rfl) (by rfl) (by rfl) (by rfl) edge64
private def patch62 : List (List Point) := [p15,p16,p36] :: patch63
private theorem edge62 : Exposed parent rest temp patch62 :=
  exposedInner (tri := [p15,p16,p36]) (D := patch63) t61 61 3
    t166 64 (by rfl) (by rfl) (by rfl) (by rfl) edge63
private def patch61 : List (List Point) := [p15,p34,p35] :: patch62
private theorem edge61 : Exposed parent rest temp patch61 :=
  exposedInner (tri := [p15,p34,p35]) (D := patch62) t50 50 2
    t165 63 (by rfl) (by rfl) (by rfl) (by rfl) edge62
private def patch60 : List (List Point) := [p15,p14,p34] :: patch61
private theorem edge60 : Exposed parent rest temp patch60 :=
  exposedInner (tri := [p15,p14,p34]) (D := patch61) t91 91 2
    t164 62 (by rfl) (by rfl) (by rfl) (by rfl) edge61
private def patch59 : List (List Point) := [p13,p34,p33] :: patch60
private theorem edge59 : Exposed parent rest temp patch59 :=
  exposedInner (tri := [p13,p34,p33]) (D := patch60) t94 94 3
    t163 61 (by rfl) (by rfl) (by rfl) (by rfl) edge60
private def patch58 : List (List Point) := [p13,p14,p34] :: patch59
private theorem edge58 : Exposed parent rest temp patch58 :=
  exposedInner (tri := [p13,p14,p34]) (D := patch59) t93 93 1
    t162 60 (by rfl) (by rfl) (by rfl) (by rfl) edge59
private def patch57 : List (List Point) := [p13,p32,p29] :: patch58
private theorem edge57 : Exposed parent rest temp patch57 :=
  exposedInner (tri := [p13,p32,p29]) (D := patch58) t16 16 2
    t157 55 (by rfl) (by rfl) (by rfl) (by rfl) edge58
private def patch56 : List (List Point) := [p13,p16,p32] :: patch57
private theorem edge56 : Exposed parent rest temp patch56 :=
  exposedInner (tri := [p13,p16,p32]) (D := patch57) t46 46 3
    t156 54 (by rfl) (by rfl) (by rfl) (by rfl) edge57
private def patch55 : List (List Point) := [p15,p32,p31] :: patch56
private theorem edge55 : Exposed parent rest temp patch55 :=
  exposedInner (tri := [p15,p32,p31]) (D := patch56) t45 45 2
    t155 53 (by rfl) (by rfl) (by rfl) (by rfl) edge56
private def patch54 : List (List Point) := [p15,p16,p32] :: patch55
private theorem edge54 : Exposed parent rest temp patch54 :=
  exposedInner (tri := [p15,p16,p32]) (D := patch55) t21 21 3
    t154 52 (by rfl) (by rfl) (by rfl) (by rfl) edge55
private def patch53 : List (List Point) := [p15,p30,p31] :: patch54
private theorem edge53 : Exposed parent rest temp patch53 :=
  exposedInner (tri := [p15,p30,p31]) (D := patch54) t26 26 2
    t153 51 (by rfl) (by rfl) (by rfl) (by rfl) edge54
private def patch52 : List (List Point) := [p15,p14,p30] :: patch53
private theorem edge52 : Exposed parent rest temp patch52 :=
  exposedInner (tri := [p15,p14,p30]) (D := patch53) t17 17 3
    t152 50 (by rfl) (by rfl) (by rfl) (by rfl) edge53
private def patch51 : List (List Point) := [p13,p30,p29] :: patch52
private theorem edge51 : Exposed parent rest temp patch51 :=
  exposedInner (tri := [p13,p30,p29]) (D := patch52) t59 59 1
    t151 49 (by rfl) (by rfl) (by rfl) (by rfl) edge52
private def patch50 : List (List Point) := [p13,p14,p30] :: patch51
private theorem edge50 : Exposed parent rest temp patch50 :=
  exposedInner (tri := [p13,p14,p30]) (D := patch51) t93 93 2
    t150 48 (by rfl) (by rfl) (by rfl) (by rfl) edge51
private def patch49 : List (List Point) := [p9,p32,p29] :: patch50
private theorem edge49 : Exposed parent rest temp patch49 :=
  exposedInner (tri := [p9,p32,p29]) (D := patch50) t13 13 1
    t149 47 (by rfl) (by rfl) (by rfl) (by rfl) edge50
private def patch48 : List (List Point) := [p9,p12,p32] :: patch49
private theorem edge48 : Exposed parent rest temp patch48 :=
  exposedInner (tri := [p9,p12,p32]) (D := patch49) t31 31 1
    t148 46 (by rfl) (by rfl) (by rfl) (by rfl) edge49
private def patch47 : List (List Point) := [p11,p32,p31] :: patch48
private theorem edge47 : Exposed parent rest temp patch47 :=
  exposedInner (tri := [p11,p32,p31]) (D := patch48) t63 63 3
    t147 45 (by rfl) (by rfl) (by rfl) (by rfl) edge48
private def patch46 : List (List Point) := [p11,p12,p32] :: patch47
private theorem edge46 : Exposed parent rest temp patch46 :=
  exposedInner (tri := [p11,p12,p32]) (D := patch47) t6 6 0
    t146 44 (by rfl) (by rfl) (by rfl) (by rfl) edge47
private def patch45 : List (List Point) := [p11,p30,p31] :: patch46
private theorem edge45 : Exposed parent rest temp patch45 :=
  exposedInner (tri := [p11,p30,p31]) (D := patch46) t69 69 2
    t145 43 (by rfl) (by rfl) (by rfl) (by rfl) edge46
private def patch44 : List (List Point) := [p11,p10,p30] :: patch45
private theorem edge44 : Exposed parent rest temp patch44 :=
  exposedInner (tri := [p11,p10,p30]) (D := patch45) t90 90 3
    t144 42 (by rfl) (by rfl) (by rfl) (by rfl) edge45
private def patch43 : List (List Point) := [p9,p30,p29] :: patch44
private theorem edge43 : Exposed parent rest temp patch43 :=
  exposedInner (tri := [p9,p30,p29]) (D := patch44) t30 30 2
    t143 41 (by rfl) (by rfl) (by rfl) (by rfl) edge44
private def patch42 : List (List Point) := [p9,p10,p30] :: patch43
private theorem edge42 : Exposed parent rest temp patch42 :=
  exposedInner (tri := [p9,p10,p30]) (D := patch43) t54 54 0
    t142 40 (by rfl) (by rfl) (by rfl) (by rfl) edge43
private def patch41 : List (List Point) := [p9,p28,p25] :: patch42
private theorem edge41 : Exposed parent rest temp patch41 :=
  exposedInner (tri := [p9,p28,p25]) (D := patch42) t15 15 2
    t137 35 (by rfl) (by rfl) (by rfl) (by rfl) edge42
private def patch40 : List (List Point) := [p9,p12,p28] :: patch41
private theorem edge40 : Exposed parent rest temp patch40 :=
  exposedInner (tri := [p9,p12,p28]) (D := patch41) t56 56 2
    t136 34 (by rfl) (by rfl) (by rfl) (by rfl) edge41
private def patch39 : List (List Point) := [p11,p28,p27] :: patch40
private theorem edge39 : Exposed parent rest temp patch39 :=
  exposedInner (tri := [p11,p28,p27]) (D := patch40) t38 38 1
    t135 33 (by rfl) (by rfl) (by rfl) (by rfl) edge40
private def patch38 : List (List Point) := [p11,p12,p28] :: patch39
private theorem edge38 : Exposed parent rest temp patch38 :=
  exposedInner (tri := [p11,p12,p28]) (D := patch39) t4 4 3
    t134 32 (by rfl) (by rfl) (by rfl) (by rfl) edge39
private def patch37 : List (List Point) := [p11,p26,p27] :: patch38
private theorem edge37 : Exposed parent rest temp patch37 :=
  exposedInner (tri := [p11,p26,p27]) (D := patch38) t87 87 2
    t133 31 (by rfl) (by rfl) (by rfl) (by rfl) edge38
private def patch36 : List (List Point) := [p11,p10,p26] :: patch37
private theorem edge36 : Exposed parent rest temp patch36 :=
  exposedInner (tri := [p11,p10,p26]) (D := patch37) t89 89 2
    t132 30 (by rfl) (by rfl) (by rfl) (by rfl) edge37
private def patch35 : List (List Point) := [p9,p26,p25] :: patch36
private theorem edge35 : Exposed parent rest temp patch35 :=
  exposedInner (tri := [p9,p26,p25]) (D := patch36) t96 96 1
    t131 29 (by rfl) (by rfl) (by rfl) (by rfl) edge36
private def patch34 : List (List Point) := [p9,p10,p26] :: patch35
private theorem edge34 : Exposed parent rest temp patch34 :=
  exposedInner (tri := [p9,p10,p26]) (D := patch35) t33 33 1
    t130 28 (by rfl) (by rfl) (by rfl) (by rfl) edge35
private def patch33 : List (List Point) := [p5,p28,p25] :: patch34
private theorem edge33 : Exposed parent rest temp patch33 :=
  exposedInner (tri := [p5,p28,p25]) (D := patch34) t23 23 0
    t129 27 (by rfl) (by rfl) (by rfl) (by rfl) edge34
private def patch32 : List (List Point) := [p5,p8,p28] :: patch33
private theorem edge32 : Exposed parent rest temp patch32 :=
  exposedInner (tri := [p5,p8,p28]) (D := patch33) t0 0 2
    t128 26 (by rfl) (by rfl) (by rfl) (by rfl) edge33
private def patch31 : List (List Point) := [p7,p28,p27] :: patch32
private theorem edge31 : Exposed parent rest temp patch31 :=
  exposedInner (tri := [p7,p28,p27]) (D := patch32) t57 57 2
    t127 25 (by rfl) (by rfl) (by rfl) (by rfl) edge32
private def patch30 : List (List Point) := [p7,p8,p28] :: patch31
private theorem edge30 : Exposed parent rest temp patch30 :=
  exposedInner (tri := [p7,p8,p28]) (D := patch31) t62 62 2
    t126 24 (by rfl) (by rfl) (by rfl) (by rfl) edge31
private def patch29 : List (List Point) := [p7,p26,p27] :: patch30
private theorem edge29 : Exposed parent rest temp patch29 :=
  exposedInner (tri := [p7,p26,p27]) (D := patch30) t82 82 2
    t125 23 (by rfl) (by rfl) (by rfl) (by rfl) edge30
private def patch28 : List (List Point) := [p7,p6,p26] :: patch29
private theorem edge28 : Exposed parent rest temp patch28 :=
  exposedInner (tri := [p7,p6,p26]) (D := patch29) t68 68 3
    t124 22 (by rfl) (by rfl) (by rfl) (by rfl) edge29
private def patch27 : List (List Point) := [p5,p26,p25] :: patch28
private theorem edge27 : Exposed parent rest temp patch27 :=
  exposedInner (tri := [p5,p26,p25]) (D := patch28) t41 41 1
    t123 21 (by rfl) (by rfl) (by rfl) (by rfl) edge28
private def patch26 : List (List Point) := [p5,p6,p26] :: patch27
private theorem edge26 : Exposed parent rest temp patch26 :=
  exposedInner (tri := [p5,p6,p26]) (D := patch27) t81 81 2
    t122 20 (by rfl) (by rfl) (by rfl) (by rfl) edge27
private def patch25 : List (List Point) := [p5,p24,p21] :: patch26
private theorem edge25 : Exposed parent rest temp patch25 :=
  exposedInner (tri := [p5,p24,p21]) (D := patch26) t24 24 1
    t117 15 (by rfl) (by rfl) (by rfl) (by rfl) edge26
private def patch24 : List (List Point) := [p5,p8,p24] :: patch25
private theorem edge24 : Exposed parent rest temp patch24 :=
  exposedInner (tri := [p5,p8,p24]) (D := patch25) t0 0 0
    t116 14 (by rfl) (by rfl) (by rfl) (by rfl) edge25
private def patch23 : List (List Point) := [p7,p24,p23] :: patch24
private theorem edge23 : Exposed parent rest temp patch23 :=
  exposedInner (tri := [p7,p24,p23]) (D := patch24) t51 51 0
    t115 13 (by rfl) (by rfl) (by rfl) (by rfl) edge24
private def patch22 : List (List Point) := [p7,p8,p24] :: patch23
private theorem edge22 : Exposed parent rest temp patch22 :=
  exposedInner (tri := [p7,p8,p24]) (D := patch23) t62 62 1
    t114 12 (by rfl) (by rfl) (by rfl) (by rfl) edge23
private def patch21 : List (List Point) := [p7,p22,p23] :: patch22
private theorem edge21 : Exposed parent rest temp patch21 :=
  exposedInner (tri := [p7,p22,p23]) (D := patch22) t86 86 3
    t113 11 (by rfl) (by rfl) (by rfl) (by rfl) edge22
private def patch20 : List (List Point) := [p7,p6,p22] :: patch21
private theorem edge20 : Exposed parent rest temp patch20 :=
  exposedInner (tri := [p7,p6,p22]) (D := patch21) t68 68 1
    t112 10 (by rfl) (by rfl) (by rfl) (by rfl) edge21
private def patch19 : List (List Point) := [p5,p22,p21] :: patch20
private theorem edge19 : Exposed parent rest temp patch19 :=
  exposedInner (tri := [p5,p22,p21]) (D := patch20) t80 80 0
    t111 9 (by rfl) (by rfl) (by rfl) (by rfl) edge20
private def patch18 : List (List Point) := [p5,p6,p22] :: patch19
private theorem edge18 : Exposed parent rest temp patch18 :=
  exposedInner (tri := [p5,p6,p22]) (D := patch19) t81 81 3
    t110 8 (by rfl) (by rfl) (by rfl) (by rfl) edge19
private def patch17 : List (List Point) := [p0,p24,p21] :: patch18
private theorem edge17 : Exposed parent rest temp patch17 :=
  exposedInner (tri := [p0,p24,p21]) (D := patch18) t29 29 0
    t109 7 (by rfl) (by rfl) (by rfl) (by rfl) edge18
private def patch16 : List (List Point) := [p0,p3,p24] :: patch17
private theorem edge16 : Exposed parent rest temp patch16 :=
  exposedInner (tri := [p0,p3,p24]) (D := patch17) t35 35 2
    t108 6 (by rfl) (by rfl) (by rfl) (by rfl) edge17
private def patch15 : List (List Point) := [p2,p24,p23] :: patch16
private theorem edge15 : Exposed parent rest temp patch15 :=
  exposedInner (tri := [p2,p24,p23]) (D := patch16) t65 65 3
    t107 5 (by rfl) (by rfl) (by rfl) (by rfl) edge16
private def patch14 : List (List Point) := [p2,p3,p24] :: patch15
private theorem edge14 : Exposed parent rest temp patch14 :=
  exposedInner (tri := [p2,p3,p24]) (D := patch15) t44 44 3
    t106 4 (by rfl) (by rfl) (by rfl) (by rfl) edge15
private def patch13 : List (List Point) := [p2,p22,p23] :: patch14
private theorem edge13 : Exposed parent rest temp patch13 :=
  exposedInner (tri := [p2,p22,p23]) (D := patch14) t73 73 1
    t105 3 (by rfl) (by rfl) (by rfl) (by rfl) edge14
private def patch12 : List (List Point) := [p2,p1,p22] :: patch13
private theorem edge12 : Exposed parent rest temp patch12 :=
  exposedInner (tri := [p2,p1,p22]) (D := patch13) t49 49 0
    t104 2 (by rfl) (by rfl) (by rfl) (by rfl) edge13
private def patch11 : List (List Point) := [p0,p22,p21] :: patch12
private theorem edge11 : Exposed parent rest temp patch11 :=
  exposedInner (tri := [p0,p22,p21]) (D := patch12) t1 1 2
    t103 1 (by rfl) (by rfl) (by rfl) (by rfl) edge12
private def patch10 : List (List Point) := [p0,p1,p22] :: patch11
private theorem edge10 : Exposed parent rest temp patch10 :=
  exposedInner (tri := [p0,p1,p22]) (D := patch11) t66 66 3
    t102 0 (by rfl) (by rfl) (by rfl) (by rfl) edge11
private def patch9 : List (List Point) := [p4,p20,p19] :: patch10
private theorem edge9 : Exposed parent rest temp patch9 :=
  exposedOuter (tri := [p4,p20,p19]) (D := patch10) t40 40 1
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge10
private def patch8 : List (List Point) := [p1,p19,p18] :: patch9
private theorem edge8 : Exposed parent rest temp patch8 :=
  exposedOuter (tri := [p1,p19,p18]) (D := patch9) t58 58 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge9
private def patch7 : List (List Point) := [p0,p17,p20] :: patch8
private theorem edge7 : Exposed parent rest temp patch7 :=
  exposedOuter (tri := [p0,p17,p20]) (D := patch8) t9 9 2
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge8
private def patch6 : List (List Point) := [p0,p18,p17] :: patch7
private theorem edge6 : Exposed parent rest temp patch6 :=
  exposedOuter (tri := [p0,p18,p17]) (D := patch7) t2 2 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge7
private def patch5 : List (List Point) := [p4,p0,p20] :: patch6
private theorem edge5 : Exposed parent rest temp patch5 :=
  exposedOuter (tri := [p4,p0,p20]) (D := patch6) t42 42 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge6
private def patch4 : List (List Point) := [p1,p4,p19] :: patch5
private theorem edge4 : Exposed parent rest temp patch4 :=
  exposedOuter (tri := [p1,p4,p19]) (D := patch5) t101 101 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge5
private def patch3 : List (List Point) := [p0,p1,p18] :: patch4
private theorem edge3 : Exposed parent rest temp patch3 :=
  exposedOuter (tri := [p0,p1,p18]) (D := patch4) t66 66 0
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge4
private def patch2 : List (List Point) := [p3,p0,p4] :: patch3
private theorem edge2 : Exposed parent rest temp patch2 :=
  exposedOuter (tri := [p3,p0,p4]) (D := patch3) t35 35 1
    ⟨⟨1,0,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge3
private def patch1 : List (List Point) := [p2,p3,p4] :: patch2
private theorem edge1 : Exposed parent rest temp patch1 :=
  exposedOuter (tri := [p2,p3,p4]) (D := patch2) t44 44 1
    ⟨⟨0,-1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge2
private def patch0 : List (List Point) := [p1,p2,p4] :: patch1
private theorem edge0 : Exposed parent rest temp patch0 :=
  exposedOuter (tri := [p1,p2,p4]) (D := patch1) t3 3 1
    ⟨⟨-1,0,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge1

theorem exposed : Exposed parent rest temp skin := edge0

private def keep101 : List Block := t101 :: []
private theorem check101 : Linked rest skin keep101 :=
  linkCons (a := t101) (xs := []) ![(false,100),(false,99),(false,25),(true,4)] (by rfl) linkNil
private def keep100 : List Block := t100 :: keep101
private theorem check100 : Linked rest skin keep100 :=
  linkCons (a := t100) (xs := keep101) ![(false,3),(false,50),(false,75),(false,101)] (by rfl) check101
private def keep99 : List Block := t99 :: keep100
private theorem check99 : Linked rest skin keep99 :=
  linkCons (a := t99) (xs := keep100) ![(true,69),(false,58),(false,101),(false,50)] (by rfl) check100
private def keep98 : List Block := t98 :: keep99
private theorem check98 : Linked rest skin keep98 :=
  linkCons (a := t98) (xs := keep99) ![(false,85),(true,67),(false,12),(false,78)] (by rfl) check99
private def keep97 : List Block := t97 :: keep98
private theorem check97 : Linked rest skin keep97 :=
  linkCons (a := t97) (xs := keep98) ![(false,60),(false,84),(false,92),(false,95)] (by rfl) check98
private def keep96 : List Block := t96 :: keep97
private theorem check96 : Linked rest skin keep96 :=
  linkCons (a := t96) (xs := keep97) ![(false,79),(true,35),(false,33),(false,84)] (by rfl) check97
private def keep95 : List Block := t95 :: keep96
private theorem check95 : Linked rest skin keep95 :=
  linkCons (a := t95) (xs := keep96) ![(false,74),(false,94),(false,78),(false,97)] (by rfl) check96
private def keep94 : List Block := t94 :: keep95
private theorem check94 : Linked rest skin keep94 :=
  linkCons (a := t94) (xs := keep95) ![(false,93),(false,95),(false,59),(true,59)] (by rfl) check95
private def keep93 : List Block := t93 :: keep94
private theorem check93 : Linked rest skin keep93 :=
  linkCons (a := t93) (xs := keep94) ![(false,94),(true,58),(true,50),(false,74)] (by rfl) check94
private def keep92 : List Block := t92 :: keep93
private theorem check92 : Linked rest skin keep92 :=
  linkCons (a := t92) (xs := keep93) ![(false,20),(false,79),(false,78),(false,97)] (by rfl) check93
private def keep91 : List Block := t91 :: keep92
private theorem check91 : Linked rest skin keep91 :=
  linkCons (a := t91) (xs := keep92) ![(false,76),(false,32),(true,60),(false,50)] (by rfl) check92
private def keep90 : List Block := t90 :: keep91
private theorem check90 : Linked rest skin keep90 :=
  linkCons (a := t90) (xs := keep91) ![(false,54),(false,89),(false,69),(true,44)] (by rfl) check91
private def keep89 : List Block := t89 :: keep90
private theorem check89 : Linked rest skin keep89 :=
  linkCons (a := t89) (xs := keep90) ![(false,90),(false,87),(true,36),(false,33)] (by rfl) check90
private def keep88 : List Block := t88 :: keep89
private theorem check88 : Linked rest skin keep88 :=
  linkCons (a := t88) (xs := keep89) ![(false,87),(false,69),(false,53),(false,83)] (by rfl) check89
private def keep87 : List Block := t87 :: keep88
private theorem check87 : Linked rest skin keep87 :=
  linkCons (a := t87) (xs := keep88) ![(false,88),(false,82),(true,37),(false,89)] (by rfl) check88
private def keep86 : List Block := t86 :: keep87
private theorem check86 : Linked rest skin keep86 :=
  linkCons (a := t86) (xs := keep87) ![(false,82),(false,83),(false,51),(true,21)] (by rfl) check87
private def keep85 : List Block := t85 :: keep86
private theorem check85 : Linked rest skin keep85 :=
  linkCons (a := t85) (xs := keep86) ![(false,98),(false,2),(true,66),(false,28)] (by rfl) check86
private def keep84 : List Block := t84 :: keep85
private theorem check84 : Linked rest skin keep84 :=
  linkCons (a := t84) (xs := keep85) ![(false,97),(false,30),(false,96),(false,54)] (by rfl) check85
private def keep83 : List Block := t83 :: keep84
private theorem check83 : Linked rest skin keep83 :=
  linkCons (a := t83) (xs := keep84) ![(false,88),(false,67),(false,53),(false,86)] (by rfl) check84
private def keep82 : List Block := t82 :: keep83
private theorem check82 : Linked rest skin keep82 :=
  linkCons (a := t82) (xs := keep83) ![(false,87),(false,86),(true,29),(false,68)] (by rfl) check83
private def keep81 : List Block := t81 :: keep82
private theorem check81 : Linked rest skin keep81 :=
  linkCons (a := t81) (xs := keep82) ![(false,80),(false,68),(true,26),(true,18)] (by rfl) check82
private def keep80 : List Block := t80 :: keep81
private theorem check80 : Linked rest skin keep80 :=
  linkCons (a := t80) (xs := keep81) ![(true,19),(false,79),(false,41),(false,81)] (by rfl) check81
private def keep79 : List Block := t79 :: keep80
private theorem check79 : Linked rest skin keep79 :=
  linkCons (a := t79) (xs := keep80) ![(false,92),(false,96),(false,41),(false,80)] (by rfl) check80
private def keep78 : List Block := t78 :: keep79
private theorem check78 : Linked rest skin keep78 :=
  linkCons (a := t78) (xs := keep79) ![(false,98),(false,28),(false,95),(false,92)] (by rfl) check79
private def keep77 : List Block := t77 :: keep78
private theorem check77 : Linked rest skin keep77 :=
  linkCons (a := t77) (xs := keep78) ![(false,8),(true,72),(false,19),(false,52)] (by rfl) check78
private def keep76 : List Block := t76 :: keep77
private theorem check76 : Linked rest skin keep76 :=
  linkCons (a := t76) (xs := keep77) ![(false,49),(false,32),(false,17),(false,91)] (by rfl) check77
private def keep75 : List Block := t75 :: keep76
private theorem check75 : Linked rest skin keep75 :=
  linkCons (a := t75) (xs := keep76) ![(false,100),(false,25),(true,63),(false,61)] (by rfl) check76
private def keep74 : List Block := t74 :: keep75
private theorem check74 : Linked rest skin keep74 :=
  linkCons (a := t74) (xs := keep75) ![(false,93),(false,32),(false,17),(false,95)] (by rfl) check75
private def keep73 : List Block := t73 :: keep74
private theorem check73 : Linked rest skin keep73 :=
  linkCons (a := t73) (xs := keep74) ![(false,72),(true,13),(false,67),(false,49)] (by rfl) check74
private def keep72 : List Block := t72 :: keep73
private theorem check72 : Linked rest skin keep72 :=
  linkCons (a := t72) (xs := keep73) ![(false,73),(false,70),(false,48),(false,67)] (by rfl) check73
private def keep71 : List Block := t71 :: keep72
private theorem check71 : Linked rest skin keep71 :=
  linkCons (a := t71) (xs := keep72) ![(false,32),(false,66),(false,28),(false,58)] (by rfl) check72
private def keep70 : List Block := t70 :: keep71
private theorem check70 : Linked rest skin keep70 :=
  linkCons (a := t70) (xs := keep71) ![(false,65),(false,5),(false,48),(false,72)] (by rfl) check71
private def keep69 : List Block := t69 :: keep70
private theorem check69 : Linked rest skin keep69 :=
  linkCons (a := t69) (xs := keep70) ![(false,26),(false,88),(true,45),(false,90)] (by rfl) check70
private def keep68 : List Block := t68 :: keep69
private theorem check68 : Linked rest skin keep68 :=
  linkCons (a := t68) (xs := keep69) ![(false,81),(true,20),(false,82),(true,28)] (by rfl) check69
private def keep67 : List Block := t67 :: keep68
private theorem check67 : Linked rest skin keep67 :=
  linkCons (a := t67) (xs := keep68) ![(false,73),(false,83),(false,72),(false,26)] (by rfl) check68
private def keep66 : List Block := t66 :: keep67
private theorem check66 : Linked rest skin keep66 :=
  linkCons (a := t66) (xs := keep67) ![(true,3),(false,71),(false,1),(true,10)] (by rfl) check67
private def keep65 : List Block := t65 :: keep66
private theorem check65 : Linked rest skin keep65 :=
  linkCons (a := t65) (xs := keep66) ![(false,64),(false,70),(false,44),(true,15)] (by rfl) check66
private def keep64 : List Block := t64 :: keep65
private theorem check64 : Linked rest skin keep64 :=
  linkCons (a := t64) (xs := keep65) ![(false,18),(false,65),(false,37),(false,55)] (by rfl) check65
private def keep63 : List Block := t63 :: keep64
private theorem check63 : Linked rest skin keep63 :=
  linkCons (a := t63) (xs := keep64) ![(false,45),(false,5),(false,6),(true,47)] (by rfl) check64
private def keep62 : List Block := t62 :: keep63
private theorem check62 : Linked rest skin keep62 :=
  linkCons (a := t62) (xs := keep63) ![(false,0),(true,22),(true,30),(false,57)] (by rfl) check63
private def keep61 : List Block := t61 :: keep62
private theorem check61 : Linked rest skin keep61 :=
  linkCons (a := t61) (xs := keep62) ![(false,21),(false,27),(false,75),(true,62)] (by rfl) check62
private def keep60 : List Block := t60 :: keep61
private theorem check60 : Linked rest skin keep60 :=
  linkCons (a := t60) (xs := keep61) ![(false,97),(false,59),(false,47),(false,30)] (by rfl) check61
private def keep59 : List Block := t59 :: keep60
private theorem check59 : Linked rest skin keep59 :=
  linkCons (a := t59) (xs := keep60) ![(false,94),(true,51),(false,34),(false,60)] (by rfl) check60
private def keep58 : List Block := t58 :: keep59
private theorem check58 : Linked rest skin keep58 :=
  linkCons (a := t58) (xs := keep59) ![(false,99),(false,71),(true,68),(true,8)] (by rfl) check59
private def keep57 : List Block := t57 :: keep58
private theorem check57 : Linked rest skin keep57 :=
  linkCons (a := t57) (xs := keep58) ![(false,51),(false,55),(true,31),(false,62)] (by rfl) check58
private def keep56 : List Block := t56 :: keep57
private theorem check56 : Linked rest skin keep56 :=
  linkCons (a := t56) (xs := keep57) ![(false,10),(false,11),(true,40),(false,15)] (by rfl) check57
private def keep55 : List Block := t55 :: keep56
private theorem check55 : Linked rest skin keep55 :=
  linkCons (a := t55) (xs := keep56) ![(false,64),(false,51),(false,57),(false,18)] (by rfl) check56
private def keep54 : List Block := t54 :: keep55
private theorem check54 : Linked rest skin keep54 :=
  linkCons (a := t54) (xs := keep55) ![(true,42),(false,84),(false,90),(false,33)] (by rfl) check55
private def keep53 : List Block := t53 :: keep54
private theorem check53 : Linked rest skin keep53 :=
  linkCons (a := t53) (xs := keep54) ![(false,7),(false,83),(false,88),(false,5)] (by rfl) check54
private def keep52 : List Block := t52 :: keep53
private theorem check52 : Linked rest skin keep52 :=
  linkCons (a := t52) (xs := keep53) ![(false,31),(false,43),(false,77),(false,11)] (by rfl) check53
private def keep51 : List Block := t51 :: keep52
private theorem check51 : Linked rest skin keep51 :=
  linkCons (a := t51) (xs := keep52) ![(true,23),(false,86),(false,57),(false,55)] (by rfl) check52
private def keep50 : List Block := t50 :: keep51
private theorem check50 : Linked rest skin keep50 :=
  linkCons (a := t50) (xs := keep51) ![(false,99),(false,100),(true,61),(false,91)] (by rfl) check51
private def keep49 : List Block := t49 :: keep50
private theorem check49 : Linked rest skin keep49 :=
  linkCons (a := t49) (xs := keep50) ![(true,12),(false,3),(false,76),(false,73)] (by rfl) check50
private def keep48 : List Block := t48 :: keep49
private theorem check48 : Linked rest skin keep48 :=
  linkCons (a := t48) (xs := keep49) ![(false,70),(false,45),(false,3),(false,72)] (by rfl) check49
private def keep47 : List Block := t47 :: keep48
private theorem check47 : Linked rest skin keep47 :=
  linkCons (a := t47) (xs := keep48) ![(false,60),(false,30),(false,14),(false,20)] (by rfl) check48
private def keep46 : List Block := t46 :: keep47
private theorem check46 : Linked rest skin keep46 :=
  linkCons (a := t46) (xs := keep47) ![(true,64),(false,27),(false,16),(true,56)] (by rfl) check47
private def keep45 : List Block := t45 :: keep46
private theorem check45 : Linked rest skin keep45 :=
  linkCons (a := t45) (xs := keep46) ![(false,63),(false,48),(true,55),(false,21)] (by rfl) check46
private def keep44 : List Block := t44 :: keep45
private theorem check44 : Linked rest skin keep44 :=
  linkCons (a := t44) (xs := keep45) ![(false,65),(true,1),(false,35),(true,14)] (by rfl) check45
private def keep43 : List Block := t43 :: keep44
private theorem check43 : Linked rest skin keep43 :=
  linkCons (a := t43) (xs := keep44) ![(false,40),(false,42),(false,52),(false,39)] (by rfl) check44
private def keep42 : List Block := t42 :: keep43
private theorem check42 : Linked rest skin keep42 :=
  linkCons (a := t42) (xs := keep43) ![(false,36),(false,43),(false,22),(true,5)] (by rfl) check43
private def keep41 : List Block := t41 :: keep42
private theorem check41 : Linked rest skin keep41 :=
  linkCons (a := t41) (xs := keep42) ![(false,79),(true,27),(false,23),(false,80)] (by rfl) check42
private def keep40 : List Block := t40 :: keep41
private theorem check40 : Linked rest skin keep40 :=
  linkCons (a := t40) (xs := keep41) ![(true,70),(true,9),(false,43),(false,25)] (by rfl) check41
private def keep39 : List Block := t39 :: keep40
private theorem check39 : Linked rest skin keep39 :=
  linkCons (a := t39) (xs := keep40) ![(false,43),(false,6),(false,31),(false,27)] (by rfl) check40
private def keep38 : List Block := t38 :: keep39
private theorem check38 : Linked rest skin keep38 :=
  linkCons (a := t38) (xs := keep39) ![(false,18),(true,39),(false,4),(false,7)] (by rfl) check39
private def keep37 : List Block := t37 :: keep38
private theorem check37 : Linked rest skin keep37 :=
  linkCons (a := t37) (xs := keep38) ![(false,36),(false,64),(false,10),(false,4)] (by rfl) check38
private def keep36 : List Block := t36 :: keep37
private theorem check36 : Linked rest skin keep36 :=
  linkCons (a := t36) (xs := keep37) ![(false,35),(false,37),(false,29),(false,42)] (by rfl) check37
private def keep35 : List Block := t35 :: keep36
private theorem check35 : Linked rest skin keep35 :=
  linkCons (a := t35) (xs := keep36) ![(false,36),(true,2),(true,16),(false,44)] (by rfl) check36
private def keep34 : List Block := t34 :: keep35
private theorem check34 : Linked rest skin keep34 :=
  linkCons (a := t34) (xs := keep35) ![(false,16),(false,59),(false,14),(true,65)] (by rfl) check35
private def keep33 : List Block := t33 :: keep34
private theorem check33 : Linked rest skin keep33 :=
  linkCons (a := t33) (xs := keep34) ![(false,96),(true,34),(false,89),(false,54)] (by rfl) check34
private def keep32 : List Block := t32 :: keep33
private theorem check32 : Linked rest skin keep32 :=
  linkCons (a := t32) (xs := keep33) ![(false,76),(false,71),(false,74),(false,91)] (by rfl) check33
private def keep31 : List Block := t31 :: keep32
private theorem check31 : Linked rest skin keep31 :=
  linkCons (a := t31) (xs := keep32) ![(false,52),(true,48),(false,13),(false,39)] (by rfl) check32
private def keep30 : List Block := t30 :: keep31
private theorem check30 : Linked rest skin keep30 :=
  linkCons (a := t30) (xs := keep31) ![(false,47),(false,60),(true,43),(false,84)] (by rfl) check31
private def keep29 : List Block := t29 :: keep30
private theorem check29 : Linked rest skin keep29 :=
  linkCons (a := t29) (xs := keep30) ![(true,17),(false,10),(false,22),(false,36)] (by rfl) check30
private def keep28 : List Block := t28 :: keep29
private theorem check28 : Linked rest skin keep28 :=
  linkCons (a := t28) (xs := keep29) ![(false,1),(false,78),(false,71),(false,85)] (by rfl) check29
private def keep27 : List Block := t27 :: keep28
private theorem check27 : Linked rest skin keep27 :=
  linkCons (a := t27) (xs := keep28) ![(false,46),(false,61),(false,39),(false,21)] (by rfl) check28
private def keep26 : List Block := t26 :: keep27
private theorem check26 : Linked rest skin keep26 :=
  linkCons (a := t26) (xs := keep27) ![(false,17),(false,67),(true,53),(false,69)] (by rfl) check27
private def keep25 : List Block := t25 :: keep26
private theorem check25 : Linked rest skin keep25 :=
  linkCons (a := t25) (xs := keep26) ![(false,75),(true,71),(false,40),(false,101)] (by rfl) check26
private def keep24 : List Block := t24 :: keep25
private theorem check24 : Linked rest skin keep24 :=
  linkCons (a := t24) (xs := keep25) ![(false,10),(true,25),(false,23),(false,0)] (by rfl) check25
private def keep23 : List Block := t23 :: keep24
private theorem check23 : Linked rest skin keep23 :=
  linkCons (a := t23) (xs := keep24) ![(true,33),(false,15),(false,41),(false,24)] (by rfl) check24
private def keep22 : List Block := t22 :: keep23
private theorem check22 : Linked rest skin keep22 :=
  linkCons (a := t22) (xs := keep23) ![(false,29),(false,11),(false,9),(false,42)] (by rfl) check23
private def keep21 : List Block := t21 :: keep22
private theorem check21 : Linked rest skin keep21 :=
  linkCons (a := t21) (xs := keep22) ![(false,27),(false,61),(false,45),(true,54)] (by rfl) check22
private def keep20 : List Block := t20 :: keep21
private theorem check20 : Linked rest skin keep20 :=
  linkCons (a := t20) (xs := keep21) ![(false,15),(false,92),(false,12),(false,47)] (by rfl) check21
private def keep19 : List Block := t19 :: keep20
private theorem check19 : Linked rest skin keep19 :=
  linkCons (a := t19) (xs := keep20) ![(false,12),(false,9),(false,11),(false,77)] (by rfl) check20
private def keep18 : List Block := t18 :: keep19
private theorem check18 : Linked rest skin keep18 :=
  linkCons (a := t18) (xs := keep19) ![(false,64),(false,55),(false,38),(false,7)] (by rfl) check19
private def keep17 : List Block := t17 :: keep18
private theorem check17 : Linked rest skin keep17 :=
  linkCons (a := t17) (xs := keep18) ![(false,76),(false,74),(false,26),(true,52)] (by rfl) check18
private def keep16 : List Block := t16 :: keep17
private theorem check16 : Linked rest skin keep16 :=
  linkCons (a := t16) (xs := keep17) ![(false,34),(false,13),(true,57),(false,46)] (by rfl) check17
private def keep15 : List Block := t15 :: keep16
private theorem check15 : Linked rest skin keep15 :=
  linkCons (a := t15) (xs := keep16) ![(false,20),(false,23),(true,41),(false,56)] (by rfl) check16
private def keep14 : List Block := t14 :: keep15
private theorem check14 : Linked rest skin keep14 :=
  linkCons (a := t14) (xs := keep15) ![(false,13),(false,34),(false,47),(false,8)] (by rfl) check15
private def keep13 : List Block := t13 :: keep14
private theorem check13 : Linked rest skin keep13 :=
  linkCons (a := t13) (xs := keep14) ![(false,31),(true,49),(false,14),(false,16)] (by rfl) check14
private def keep12 : List Block := t12 :: keep13
private theorem check12 : Linked rest skin keep12 :=
  linkCons (a := t12) (xs := keep13) ![(false,98),(false,20),(false,8),(false,19)] (by rfl) check13
private def keep11 : List Block := t11 :: keep12
private theorem check11 : Linked rest skin keep11 :=
  linkCons (a := t11) (xs := keep12) ![(false,22),(false,56),(false,19),(false,52)] (by rfl) check12
private def keep10 : List Block := t10 :: keep11
private theorem check10 : Linked rest skin keep10 :=
  linkCons (a := t10) (xs := keep11) ![(false,24),(false,37),(false,56),(false,29)] (by rfl) check11
private def keep9 : List Block := t9 :: keep10
private theorem check9 : Linked rest skin keep9 :=
  linkCons (a := t9) (xs := keep10) ![(false,19),(false,22),(true,7),(false,2)] (by rfl) check10
private def keep8 : List Block := t8 :: keep9
private theorem check8 : Linked rest skin keep8 :=
  linkCons (a := t8) (xs := keep9) ![(true,73),(false,14),(false,77),(false,12)] (by rfl) check9
private def keep7 : List Block := t7 :: keep8
private theorem check7 : Linked rest skin keep7 :=
  linkCons (a := t7) (xs := keep8) ![(false,5),(false,18),(false,38),(false,53)] (by rfl) check8
private def keep6 : List Block := t6 :: keep7
private theorem check6 : Linked rest skin keep6 :=
  linkCons (a := t6) (xs := keep7) ![(true,46),(false,63),(false,39),(false,4)] (by rfl) check7
private def keep5 : List Block := t5 :: keep6
private theorem check5 : Linked rest skin keep5 :=
  linkCons (a := t5) (xs := keep6) ![(false,53),(false,70),(false,63),(false,7)] (by rfl) check6
private def keep4 : List Block := t4 :: keep5
private theorem check4 : Linked rest skin keep4 :=
  linkCons (a := t4) (xs := keep5) ![(false,6),(false,38),(false,37),(true,38)] (by rfl) check5
private def keep3 : List Block := t3 :: keep4
private theorem check3 : Linked rest skin keep3 :=
  linkCons (a := t3) (xs := keep4) ![(false,100),(true,0),(false,48),(false,49)] (by rfl) check4
private def keep2 : List Block := t2 :: keep3
private theorem check2 : Linked rest skin keep2 :=
  linkCons (a := t2) (xs := keep3) ![(false,85),(false,1),(false,9),(true,6)] (by rfl) check3
private def keep1 : List Block := t1 :: keep2
private theorem check1 : Linked rest skin keep1 :=
  linkCons (a := t1) (xs := keep2) ![(false,28),(false,66),(true,11),(false,2)] (by rfl) check2
private def keep0 : List Block := t0 :: keep1
private theorem check0 : Linked rest skin keep0 :=
  linkCons (a := t0) (xs := keep1) ![(true,24),(false,62),(true,32),(false,24)] (by rfl) check1

theorem linked : Linked rest skin rest := check0

#print axioms exposed
#print axioms linked
end PolyHex.TileCert.P0
