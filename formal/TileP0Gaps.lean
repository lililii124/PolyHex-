import TileP0Data
import TileCorners

/-! Two sample points outside the retained union for P0. -/
namespace PolyHex.TileCert.P0
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def miss1s101 : List Block := t101 :: []
private theorem miss1p101 : Away g1 miss1s101 :=
  awayCons (a := t101) (ts := []) ⟨⟨-11,13,-16⟩,-733824⟩ (by rfl) awayNil
private def miss1s100 : List Block := t100 :: miss1s101
private theorem miss1p100 : Away g1 miss1s100 :=
  awayCons (a := t100) (ts := miss1s101) ⟨⟨-135,-1343,1208⟩,55403712⟩ (by rfl) miss1p101
private def miss1s99 : List Block := t99 :: miss1s100
private theorem miss1p99 : Away g1 miss1s99 :=
  awayCons (a := t99) (ts := miss1s100) ⟨⟨-525,-1861,736⟩,61274304⟩ (by rfl) miss1p100
private def miss1s98 : List Block := t98 :: miss1s99
private theorem miss1p98 : Away g1 miss1s98 :=
  awayCons (a := t98) (ts := miss1s99) ⟨⟨1,-7,16⟩,428064⟩ (by rfl) miss1p99
private def miss1s97 : List Block := t97 :: miss1s98
private theorem miss1p97 : Away g1 miss1s97 :=
  awayCons (a := t97) (ts := miss1s98) ⟨⟨77465,-134953,-116621⟩,1628172000⟩ (by rfl) miss1p98
private def miss1s96 : List Block := t96 :: miss1s97
private theorem miss1p96 : Away g1 miss1s96 :=
  awayCons (a := t96) (ts := miss1s97) ⟨⟨-245,-857,-676⟩,5595408⟩ (by rfl) miss1p97
private def miss1s95 : List Block := t95 :: miss1s96
private theorem miss1p95 : Away g1 miss1s95 :=
  awayCons (a := t95) (ts := miss1s96) ⟨⟨-9813,-18173,-44512⟩,-126859824⟩ (by rfl) miss1p96
private def miss1s94 : List Block := t94 :: miss1s95
private theorem miss1p94 : Away g1 miss1s94 :=
  awayCons (a := t94) (ts := miss1s95) ⟨⟨1,-7,16⟩,428064⟩ (by rfl) miss1p95
private def miss1s93 : List Block := t93 :: miss1s94
private theorem miss1p93 : Away g1 miss1s93 :=
  awayCons (a := t93) (ts := miss1s94) ⟨⟨1,-7,16⟩,428064⟩ (by rfl) miss1p94
private def miss1s92 : List Block := t92 :: miss1s93
private theorem miss1p92 : Away g1 miss1s92 :=
  awayCons (a := t92) (ts := miss1s93) ⟨⟨104971,51499,235940⟩,1678714128⟩ (by rfl) miss1p93
private def miss1s91 : List Block := t91 :: miss1s92
private theorem miss1p91 : Away g1 miss1s91 :=
  awayCons (a := t91) (ts := miss1s92) ⟨⟨-15,-407,452⟩,17978688⟩ (by rfl) miss1p92
private def miss1s90 : List Block := t90 :: miss1s91
private theorem miss1p90 : Away g1 miss1s90 :=
  awayCons (a := t90) (ts := miss1s91) ⟨⟨-115,-42,57⟩,798798⟩ (by rfl) miss1p91
private def miss1s89 : List Block := t89 :: miss1s90
private theorem miss1p89 : Away g1 miss1s89 :=
  awayCons (a := t89) (ts := miss1s90) ⟨⟨-35,-37,-26⟩,91728⟩ (by rfl) miss1p90
private def miss1s88 : List Block := t88 :: miss1s89
private theorem miss1p88 : Away g1 miss1s88 :=
  awayCons (a := t88) (ts := miss1s89) ⟨⟨-2668,-1484,-79⟩,1559376⟩ (by rfl) miss1p89
private def miss1s87 : List Block := t87 :: miss1s88
private theorem miss1p87 : Away g1 miss1s87 :=
  awayCons (a := t87) (ts := miss1s88) ⟨⟨31,-777,300⟩,13300560⟩ (by rfl) miss1p88
private def miss1s86 : List Block := t86 :: miss1s87
private theorem miss1p86 : Away g1 miss1s86 :=
  awayCons (a := t86) (ts := miss1s87) ⟨⟨-843,-259,-104⟩,-3027024⟩ (by rfl) miss1p87
private def miss1s85 : List Block := t85 :: miss1s86
private theorem miss1p85 : Away g1 miss1s85 :=
  awayCons (a := t85) (ts := miss1s86) ⟨⟨1,-7,16⟩,428064⟩ (by rfl) miss1p86
private def miss1s84 : List Block := t84 :: miss1s85
private theorem miss1p84 : Away g1 miss1s84 :=
  awayCons (a := t84) (ts := miss1s85) ⟨⟨-1003,-2968,-2321⟩,20122830⟩ (by rfl) miss1p85
private def miss1s83 : List Block := t83 :: miss1s84
private theorem miss1p83 : Away g1 miss1s83 :=
  awayCons (a := t83) (ts := miss1s84) ⟨⟨-341,0,-192⟩,-3760848⟩ (by rfl) miss1p84
private def miss1s82 : List Block := t82 :: miss1s83
private theorem miss1p82 : Away g1 miss1s82 :=
  awayCons (a := t82) (ts := miss1s83) ⟨⟨-1011,-259,-1028⟩,-10732176⟩ (by rfl) miss1p83
private def miss1s81 : List Block := t81 :: miss1s82
private theorem miss1p81 : Away g1 miss1s81 :=
  awayCons (a := t81) (ts := miss1s82) ⟨⟨-49,-205,16⟩,2660112⟩ (by rfl) miss1p82
private def miss1s80 : List Block := t80 :: miss1s81
private theorem miss1p80 : Away g1 miss1s80 :=
  awayCons (a := t80) (ts := miss1s81) ⟨⟨-245,79,992⟩,7613424⟩ (by rfl) miss1p81
private def miss1s79 : List Block := t79 :: miss1s80
private theorem miss1p79 : Away g1 miss1s79 :=
  awayCons (a := t79) (ts := miss1s80) ⟨⟨245,-507,444⟩,12016368⟩ (by rfl) miss1p80
private def miss1s78 : List Block := t78 :: miss1s79
private theorem miss1p78 : Away g1 miss1s78 :=
  awayCons (a := t78) (ts := miss1s79) ⟨⟨-9813,-24029,-36928⟩,147773808⟩ (by rfl) miss1p79
private def miss1s77 : List Block := t77 :: miss1s78
private theorem miss1p77 : Away g1 miss1s77 :=
  awayCons (a := t77) (ts := miss1s78) ⟨⟨5,-3,0⟩,61152⟩ (by rfl) miss1p78
private def miss1s76 : List Block := t76 :: miss1s77
private theorem miss1p76 : Away g1 miss1s76 :=
  awayCons (a := t76) (ts := miss1s77) ⟨⟨-645,-1981,1216⟩,61274304⟩ (by rfl) miss1p77
private def miss1s75 : List Block := t75 :: miss1s76
private theorem miss1p75 : Away g1 miss1s75 :=
  awayCons (a := t75) (ts := miss1s76) ⟨⟨-1,7,-16⟩,-489216⟩ (by rfl) miss1p76
private def miss1s74 : List Block := t74 :: miss1s75
private theorem miss1p74 : Away g1 miss1s74 :=
  awayCons (a := t74) (ts := miss1s75) ⟨⟨-118557,3283,2195⟩,-867379968⟩ (by rfl) miss1p75
private def miss1s73 : List Block := t73 :: miss1s74
private theorem miss1p73 : Away g1 miss1s73 :=
  awayCons (a := t73) (ts := miss1s74) ⟨⟨-6560,0,2049⟩,-31829616⟩ (by rfl) miss1p74
private def miss1s72 : List Block := t72 :: miss1s73
private theorem miss1p72 : Away g1 miss1s72 :=
  awayCons (a := t72) (ts := miss1s73) ⟨⟨-1324,-1484,-2095⟩,-24124464⟩ (by rfl) miss1p73
private def miss1s71 : List Block := t71 :: miss1s72
private theorem miss1p71 : Away g1 miss1s71 :=
  awayCons (a := t71) (ts := miss1s72) ⟨⟨9,-31,64⟩,1834560⟩ (by rfl) miss1p72
private def miss1s70 : List Block := t70 :: miss1s71
private theorem miss1p70 : Away g1 miss1s70 :=
  awayCons (a := t70) (ts := miss1s71) ⟨⟨709,-791,-1242⟩,-3760848⟩ (by rfl) miss1p71
private def miss1s69 : List Block := t69 :: miss1s70
private theorem miss1p69 : Away g1 miss1s69 :=
  awayCons (a := t69) (ts := miss1s70) ⟨⟨-66769,-12537,-11241⟩,-373516416⟩ (by rfl) miss1p70
private def miss1s68 : List Block := t68 :: miss1s69
private theorem miss1p68 : Away g1 miss1s68 :=
  awayCons (a := t68) (ts := miss1s69) ⟨⟨-23,0,3⟩,-64974⟩ (by rfl) miss1p69
private def miss1s67 : List Block := t67 :: miss1s68
private theorem miss1p67 : Away g1 miss1s67 :=
  awayCons (a := t67) (ts := miss1s68) ⟨⟨-2668,-1484,-79⟩,1559376⟩ (by rfl) miss1p68
private def miss1s66 : List Block := t66 :: miss1s67
private theorem miss1p66 : Away g1 miss1s66 :=
  awayCons (a := t66) (ts := miss1s67) ⟨⟨-21,19,72⟩,91728⟩ (by rfl) miss1p67
private def miss1s65 : List Block := t65 :: miss1s66
private theorem miss1p65 : Away g1 miss1s65 :=
  awayCons (a := t65) (ts := miss1s66) ⟨⟨11,-9,2⟩,91728⟩ (by rfl) miss1p66
private def miss1s64 : List Block := t64 :: miss1s65
private theorem miss1p64 : Away g1 miss1s64 :=
  awayCons (a := t64) (ts := miss1s65) ⟨⟨0,-109,-143⟩,-1009008⟩ (by rfl) miss1p65
private def miss1s63 : List Block := t63 :: miss1s64
private theorem miss1p63 : Away g1 miss1s63 :=
  awayCons (a := t63) (ts := miss1s64) ⟨⟨-59,-98,-181⟩,-2136498⟩ (by rfl) miss1p64
private def miss1s62 : List Block := t62 :: miss1s63
private theorem miss1p62 : Away g1 miss1s62 :=
  awayCons (a := t62) (ts := miss1s63) ⟨⟨0,-23,-19⟩,-57330⟩ (by rfl) miss1p63
private def miss1s61 : List Block := t61 :: miss1s62
private theorem miss1p61 : Away g1 miss1s61 :=
  awayCons (a := t61) (ts := miss1s62) ⟨⟨-1,7,-16⟩,-489216⟩ (by rfl) miss1p62
private def miss1s60 : List Block := t60 :: miss1s61
private theorem miss1p60 : Away g1 miss1s60 :=
  awayCons (a := t60) (ts := miss1s61) ⟨⟨359,-343,1005⟩,22972768⟩ (by rfl) miss1p61
private def miss1s59 : List Block := t59 :: miss1s60
private theorem miss1p59 : Away g1 miss1s59 :=
  awayCons (a := t59) (ts := miss1s60) ⟨⟨41,-49,61⟩,2086812⟩ (by rfl) miss1p60
private def miss1s58 : List Block := t58 :: miss1s59
private theorem miss1p58 : Away g1 miss1s58 :=
  awayCons (a := t58) (ts := miss1s59) ⟨⟨-5,3,0⟩,-122304⟩ (by rfl) miss1p59
private def miss1s57 : List Block := t57 :: miss1s58
private theorem miss1p57 : Away g1 miss1s57 :=
  awayCons (a := t57) (ts := miss1s58) ⟨⟨-261,-901,-1028⟩,-5411952⟩ (by rfl) miss1p58
private def miss1s56 : List Block := t56 :: miss1s57
private theorem miss1p56 : Away g1 miss1s56 :=
  awayCons (a := t56) (ts := miss1s57) ⟨⟨2805,-247,-1472⟩,-26692848⟩ (by rfl) miss1p57
private def miss1s55 : List Block := t55 :: miss1s56
private theorem miss1p55 : Away g1 miss1s55 :=
  awayCons (a := t55) (ts := miss1s56) ⟨⟨-261,-2209,-2744⟩,-17520048⟩ (by rfl) miss1p56
private def miss1s54 : List Block := t54 :: miss1s55
private theorem miss1p54 : Away g1 miss1s54 :=
  awayCons (a := t54) (ts := miss1s55) ⟨⟨-20975,-58331,-50707⟩,317378880⟩ (by rfl) miss1p55
private def miss1s53 : List Block := t53 :: miss1s54
private theorem miss1p53 : Away g1 miss1s53 :=
  awayCons (a := t53) (ts := miss1s54) ⟨⟨-59,-42,-27⟩,-271362⟩ (by rfl) miss1p54
private def miss1s52 : List Block := t52 :: miss1s53
private theorem miss1p52 : Away g1 miss1s52 :=
  awayCons (a := t52) (ts := miss1s53) ⟨⟨59,-21,-36⟩,-351624⟩ (by rfl) miss1p53
private def miss1s51 : List Block := t51 :: miss1s52
private theorem miss1p51 : Away g1 miss1s51 :=
  awayCons (a := t51) (ts := miss1s52) ⟨⟨-261,-845,-664⟩,-2843568⟩ (by rfl) miss1p52
private def miss1s50 : List Block := t50 :: miss1s51
private theorem miss1p50 : Away g1 miss1s50 :=
  awayCons (a := t50) (ts := miss1s51) ⟨⟨-5,3,0⟩,-122304⟩ (by rfl) miss1p51
private def miss1s49 : List Block := t49 :: miss1s50
private theorem miss1p49 : Away g1 miss1s49 :=
  awayCons (a := t49) (ts := miss1s50) ⟨⟨-3979,2933,3046⟩,-47973744⟩ (by rfl) miss1p50
private def miss1s48 : List Block := t48 :: miss1s49
private theorem miss1p48 : Away g1 miss1s48 :=
  awayCons (a := t48) (ts := miss1s49) ⟨⟨92,-476,-1447⟩,-17611776⟩ (by rfl) miss1p49
private def miss1s47 : List Block := t47 :: miss1s48
private theorem miss1p47 : Away g1 miss1s47 :=
  awayCons (a := t47) (ts := miss1s48) ⟨⟨2063,-441,-1110⟩,-13308204⟩ (by rfl) miss1p48
private def miss1s46 : List Block := t46 :: miss1s47
private theorem miss1p46 : Away g1 miss1s46 :=
  awayCons (a := t46) (ts := miss1s47) ⟨⟨5,-3,0⟩,61152⟩ (by rfl) miss1p47
private def miss1s45 : List Block := t45 :: miss1s46
private theorem miss1p45 : Away g1 miss1s45 :=
  awayCons (a := t45) (ts := miss1s46) ⟨⟨-8283,-20839,14395⟩,660212280⟩ (by rfl) miss1p46
private def miss1s44 : List Block := t44 :: miss1s45
private theorem miss1p44 : Away g1 miss1s44 :=
  awayCons (a := t44) (ts := miss1s45) ⟨⟨-11,-9,2⟩,91728⟩ (by rfl) miss1p45
private def miss1s43 : List Block := t43 :: miss1s44
private theorem miss1p43 : Away g1 miss1s43 :=
  awayCons (a := t43) (ts := miss1s44) ⟨⟨10929,665,-1298⟩,-59531472⟩ (by rfl) miss1p44
private def miss1s42 : List Block := t42 :: miss1s43
private theorem miss1p42 : Away g1 miss1s42 :=
  awayCons (a := t42) (ts := miss1s43) ⟨⟨15,1,-34⟩,-733824⟩ (by rfl) miss1p43
private def miss1s41 : List Block := t41 :: miss1s42
private theorem miss1p41 : Away g1 miss1s41 :=
  awayCons (a := t41) (ts := miss1s42) ⟨⟨245,-1611,-468⟩,17703504⟩ (by rfl) miss1p42
private def miss1s40 : List Block := t40 :: miss1s41
private theorem miss1p40 : Away g1 miss1s40 :=
  awayCons (a := t40) (ts := miss1s41) ⟨⟨-1,7,-16⟩,-489216⟩ (by rfl) miss1p41
private def miss1s39 : List Block := t39 :: miss1s40
private theorem miss1p39 : Away g1 miss1s39 :=
  awayCons (a := t39) (ts := miss1s40) ⟨⟨6861,-931,415⟩,19033560⟩ (by rfl) miss1p40
private def miss1s38 : List Block := t38 :: miss1s39
private theorem miss1p38 : Away g1 miss1s38 :=
  awayCons (a := t38) (ts := miss1s39) ⟨⟨-213,-709,220⟩,10090080⟩ (by rfl) miss1p39
private def miss1s37 : List Block := t37 :: miss1s38
private theorem miss1p37 : Away g1 miss1s37 :=
  awayCons (a := t37) (ts := miss1s38) ⟨⟨213,7,-22⟩,-1009008⟩ (by rfl) miss1p38
private def miss1s36 : List Block := t36 :: miss1s37
private theorem miss1p36 : Away g1 miss1s36 :=
  awayCons (a := t36) (ts := miss1s37) ⟨⟨21,-43,22⟩,1009008⟩ (by rfl) miss1p37
private def miss1s35 : List Block := t35 :: miss1s36
private theorem miss1p35 : Away g1 miss1s35 :=
  awayCons (a := t35) (ts := miss1s36) ⟨⟨11,-9,-2⟩,-91728⟩ (by rfl) miss1p36
private def miss1s34 : List Block := t34 :: miss1s35
private theorem miss1p34 : Away g1 miss1s34 :=
  awayCons (a := t34) (ts := miss1s35) ⟨⟨5,-3,0⟩,61152⟩ (by rfl) miss1p35
private def miss1s33 : List Block := t33 :: miss1s34
private theorem miss1p33 : Away g1 miss1s33 :=
  awayCons (a := t33) (ts := miss1s34) ⟨⟨245,-423,66⟩,8163792⟩ (by rfl) miss1p34
private def miss1s32 : List Block := t32 :: miss1s33
private theorem miss1p32 : Away g1 miss1s32 :=
  awayCons (a := t32) (ts := miss1s33) ⟨⟨9,-31,64⟩,1834560⟩ (by rfl) miss1p33
private def miss1s31 : List Block := t31 :: miss1s32
private theorem miss1p31 : Away g1 miss1s31 :=
  awayCons (a := t31) (ts := miss1s32) ⟨⟨1469,-147,-513⟩,-9524424⟩ (by rfl) miss1p32
private def miss1s30 : List Block := t30 :: miss1s31
private theorem miss1p30 : Away g1 miss1s30 :=
  awayCons (a := t30) (ts := miss1s31) ⟨⟨-17,-56,-55⟩,240786⟩ (by rfl) miss1p31
private def miss1s29 : List Block := t29 :: miss1s30
private theorem miss1p29 : Away g1 miss1s29 :=
  awayCons (a := t29) (ts := miss1s30) ⟨⟨217,-247,-82⟩,1375920⟩ (by rfl) miss1p30
private def miss1s28 : List Block := t28 :: miss1s29
private theorem miss1p28 : Away g1 miss1s28 :=
  awayCons (a := t28) (ts := miss1s29) ⟨⟨-213,-29,392⟩,4678128⟩ (by rfl) miss1p29
private def miss1s27 : List Block := t27 :: miss1s28
private theorem miss1p27 : Away g1 miss1s27 :=
  awayCons (a := t27) (ts := miss1s28) ⟨⟨21,-19,16⟩,733824⟩ (by rfl) miss1p28
private def miss1s26 : List Block := t26 :: miss1s27
private theorem miss1p26 : Away g1 miss1s26 :=
  awayCons (a := t26) (ts := miss1s27) ⟨⟨-6187,889,737⟩,-51000768⟩ (by rfl) miss1p27
private def miss1s25 : List Block := t25 :: miss1s26
private theorem miss1p25 : Away g1 miss1s25 :=
  awayCons (a := t25) (ts := miss1s26) ⟨⟨-627,-2395,2224⟩,102001536⟩ (by rfl) miss1p26
private def miss1s24 : List Block := t24 :: miss1s25
private theorem miss1p24 : Away g1 miss1s24 :=
  awayCons (a := t24) (ts := miss1s25) ⟨⟨189,-247,72⟩,2660112⟩ (by rfl) miss1p25
private def miss1s23 : List Block := t23 :: miss1s24
private theorem miss1p23 : Away g1 miss1s23 :=
  awayCons (a := t23) (ts := miss1s24) ⟨⟨245,-247,-236⟩,91728⟩ (by rfl) miss1p24
private def miss1s22 : List Block := t22 :: miss1s23
private theorem miss1p22 : Away g1 miss1s22 :=
  awayCons (a := t22) (ts := miss1s23) ⟨⟨35,-33,-44⟩,-91728⟩ (by rfl) miss1p23
private def miss1s21 : List Block := t21 :: miss1s22
private theorem miss1p21 : Away g1 miss1s21 :=
  awayCons (a := t21) (ts := miss1s22) ⟨⟨-59,-98,-181⟩,-2136498⟩ (by rfl) miss1p22
private def miss1s20 : List Block := t20 :: miss1s21
private theorem miss1p20 : Away g1 miss1s20 :=
  awayCons (a := t20) (ts := miss1s21) ⟨⟨1951,-273,-480⟩,-7995624⟩ (by rfl) miss1p21
private def miss1s19 : List Block := t19 :: miss1s20
private theorem miss1p19 : Away g1 miss1s19 :=
  awayCons (a := t19) (ts := miss1s20) ⟨⟨35,-9,-12⟩,-122304⟩ (by rfl) miss1p20
private def miss1s18 : List Block := t18 :: miss1s19
private theorem miss1p18 : Away g1 miss1s18 :=
  awayCons (a := t18) (ts := miss1s19) ⟨⟨44,-11,8⟩,366912⟩ (by rfl) miss1p19
private def miss1s17 : List Block := t17 :: miss1s18
private theorem miss1p17 : Away g1 miss1s17 :=
  awayCons (a := t17) (ts := miss1s18) ⟨⟨-115,-42,57⟩,798798⟩ (by rfl) miss1p18
private def miss1s16 : List Block := t16 :: miss1s17
private theorem miss1p16 : Away g1 miss1s16 :=
  awayCons (a := t16) (ts := miss1s17) ⟨⟨1013,-147,171⟩,5289648⟩ (by rfl) miss1p17
private def miss1s15 : List Block := t15 :: miss1s16
private theorem miss1p15 : Away g1 miss1s15 :=
  awayCons (a := t15) (ts := miss1s16) ⟨⟨23,0,-3⟩,-110838⟩ (by rfl) miss1p16
private def miss1s14 : List Block := t14 :: miss1s15
private theorem miss1p14 : Away g1 miss1s14 :=
  awayCons (a := t14) (ts := miss1s15) ⟨⟨2,0,-3⟩,-53508⟩ (by rfl) miss1p15
private def miss1s13 : List Block := t13 :: miss1s14
private theorem miss1p13 : Away g1 miss1s13 :=
  awayCons (a := t13) (ts := miss1s14) ⟨⟨1241,-147,-171⟩,-2117388⟩ (by rfl) miss1p14
private def miss1s12 : List Block := t12 :: miss1s13
private theorem miss1p12 : Away g1 miss1s12 :=
  awayCons (a := t12) (ts := miss1s13) ⟨⟨26175,-2821,-13982⟩,-243537840⟩ (by rfl) miss1p13
private def miss1s11 : List Block := t11 :: miss1s12
private theorem miss1p11 : Away g1 miss1s11 :=
  awayCons (a := t11) (ts := miss1s12) ⟨⟨23,-3,0⟩,-7644⟩ (by rfl) miss1p12
private def miss1s10 : List Block := t10 :: miss1s11
private theorem miss1p10 : Away g1 miss1s10 :=
  awayCons (a := t10) (ts := miss1s11) ⟨⟨843,-247,-314⟩,-4678128⟩ (by rfl) miss1p11
private def miss1s9 : List Block := t9 :: miss1s10
private theorem miss1p9 : Away g1 miss1s9 :=
  awayCons (a := t9) (ts := miss1s10) ⟨⟨105,-17,-46⟩,-825552⟩ (by rfl) miss1p10
private def miss1s8 : List Block := t8 :: miss1s9
private theorem miss1p8 : Away g1 miss1s8 :=
  awayCons (a := t8) (ts := miss1s9) ⟨⟨2,0,-3⟩,-53508⟩ (by rfl) miss1p9
private def miss1s7 : List Block := t7 :: miss1s8
private theorem miss1p7 : Away g1 miss1s7 :=
  awayCons (a := t7) (ts := miss1s8) ⟨⟨261,-259,-248⟩,91728⟩ (by rfl) miss1p8
private def miss1s6 : List Block := t6 :: miss1s7
private theorem miss1p6 : Away g1 miss1s6 :=
  awayCons (a := t6) (ts := miss1s7) ⟨⟨-621,-266,200⟩,9172800⟩ (by rfl) miss1p7
private def miss1s5 : List Block := t5 :: miss1s6
private theorem miss1p5 : Away g1 miss1s5 :=
  awayCons (a := t5) (ts := miss1s6) ⟨⟨-649,31,-118⟩,-5411952⟩ (by rfl) miss1p6
private def miss1s4 : List Block := t4 :: miss1s5
private theorem miss1p4 : Away g1 miss1s4 :=
  awayCons (a := t4) (ts := miss1s5) ⟨⟨0,-23,-19⟩,-57330⟩ (by rfl) miss1p5
private def miss1s3 : List Block := t3 :: miss1s4
private theorem miss1p3 : Away g1 miss1s3 :=
  awayCons (a := t3) (ts := miss1s4) ⟨⟨-776,0,-1335⟩,-35590464⟩ (by rfl) miss1p4
private def miss1s2 : List Block := t2 :: miss1s3
private theorem miss1p2 : Away g1 miss1s2 :=
  awayCons (a := t2) (ts := miss1s3) ⟨⟨21,43,146⟩,275184⟩ (by rfl) miss1p3
private def miss1s1 : List Block := t1 :: miss1s2
private theorem miss1p1 : Away g1 miss1s1 :=
  awayCons (a := t1) (ts := miss1s2) ⟨⟨-3,1,12⟩,91728⟩ (by rfl) miss1p2
private def miss1s0 : List Block := t0 :: miss1s1
private theorem miss1p0 : Away g1 miss1s0 :=
  awayCons (a := t0) (ts := miss1s1) ⟨⟨-915,-247,216⟩,7980336⟩ (by rfl) miss1p1

theorem away1 : Away g1 rest := miss1p0
#print axioms away1

private def miss2s101 : List Block := t101 :: []
private theorem miss2p101 : Away g2 miss2s101 :=
  awayCons (a := t101) (ts := []) ⟨⟨-11,13,-16⟩,-733824⟩ (by rfl) awayNil
private def miss2s100 : List Block := t100 :: miss2s101
private theorem miss2p100 : Away g2 miss2s100 :=
  awayCons (a := t100) (ts := miss2s101) ⟨⟨-11,13,-16⟩,-733824⟩ (by rfl) miss2p101
private def miss2s99 : List Block := t99 :: miss2s100
private theorem miss2p99 : Away g2 miss2s99 :=
  awayCons (a := t99) (ts := miss2s100) ⟨⟨645,5117,-4352⟩,-205103808⟩ (by rfl) miss2p100
private def miss2s98 : List Block := t98 :: miss2s99
private theorem miss2p98 : Away g2 miss2s98 :=
  awayCons (a := t98) (ts := miss2s99) ⟨⟨9813,24029,36928⟩,-147773808⟩ (by rfl) miss2p99
private def miss2s97 : List Block := t97 :: miss2s98
private theorem miss2p97 : Away g2 miss2s97 :=
  awayCons (a := t97) (ts := miss2s98) ⟨⟨-104971,-51499,-235940⟩,-1678714128⟩ (by rfl) miss2p98
private def miss2s96 : List Block := t96 :: miss2s97
private theorem miss2p96 : Away g2 miss2s96 :=
  awayCons (a := t96) (ts := miss2s97) ⟨⟨0,23,19⟩,-118482⟩ (by rfl) miss2p97
private def miss2s95 : List Block := t95 :: miss2s96
private theorem miss2p95 : Away g2 miss2s95 :=
  awayCons (a := t95) (ts := miss2s96) ⟨⟨-77465,134953,116621⟩,-1628172000⟩ (by rfl) miss2p96
private def miss2s94 : List Block := t94 :: miss2s95
private theorem miss2p94 : Away g2 miss2s94 :=
  awayCons (a := t94) (ts := miss2s95) ⟨⟨-41,49,-61⟩,-2086812⟩ (by rfl) miss2p95
private def miss2s93 : List Block := t93 :: miss2s94
private theorem miss2p93 : Away g2 miss2s93 :=
  awayCons (a := t93) (ts := miss2s94) ⟨⟨2,0,-3⟩,-26754⟩ (by rfl) miss2p94
private def miss2s92 : List Block := t92 :: miss2s93
private theorem miss2p92 : Away g2 miss2s92 :=
  awayCons (a := t92) (ts := miss2s93) ⟨⟨0,341,58⟩,-4402944⟩ (by rfl) miss2p93
private def miss2s91 : List Block := t91 :: miss2s92
private theorem miss2p91 : Away g2 miss2s91 :=
  awayCons (a := t91) (ts := miss2s92) ⟨⟨-5,3,0⟩,-122304⟩ (by rfl) miss2p92
private def miss2s90 : List Block := t90 :: miss2s91
private theorem miss2p90 : Away g2 miss2s90 :=
  awayCons (a := t90) (ts := miss2s91) ⟨⟨-437,259,-202⟩,-8163792⟩ (by rfl) miss2p91
private def miss2s89 : List Block := t89 :: miss2s90
private theorem miss2p89 : Away g2 miss2s89 :=
  awayCons (a := t89) (ts := miss2s90) ⟨⟨-23,0,3⟩,-64974⟩ (by rfl) miss2p90
private def miss2s88 : List Block := t88 :: miss2s89
private theorem miss2p88 : Away g2 miss2s88 :=
  awayCons (a := t88) (ts := miss2s89) ⟨⟨-843,-259,-104⟩,-3027024⟩ (by rfl) miss2p89
private def miss2s87 : List Block := t87 :: miss2s88
private theorem miss2p87 : Away g2 miss2s87 :=
  awayCons (a := t87) (ts := miss2s88) ⟨⟨-23,0,3⟩,-64974⟩ (by rfl) miss2p88
private def miss2s86 : List Block := t86 :: miss2s87
private theorem miss2p86 : Away g2 miss2s86 :=
  awayCons (a := t86) (ts := miss2s87) ⟨⟨-2,0,-11⟩,-91728⟩ (by rfl) miss2p87
private def miss2s85 : List Block := t85 :: miss2s86
private theorem miss2p85 : Away g2 miss2s85 :=
  awayCons (a := t85) (ts := miss2s86) ⟨⟨213,29,-392⟩,-4678128⟩ (by rfl) miss2p86
private def miss2s84 : List Block := t84 :: miss2s85
private theorem miss2p84 : Away g2 miss2s84 :=
  awayCons (a := t84) (ts := miss2s85) ⟨⟨20975,58331,50707⟩,-317378880⟩ (by rfl) miss2p85
private def miss2s83 : List Block := t83 :: miss2s84
private theorem miss2p83 : Away g2 miss2s83 :=
  awayCons (a := t83) (ts := miss2s84) ⟨⟨-341,0,-192⟩,-3760848⟩ (by rfl) miss2p84
private def miss2s82 : List Block := t82 :: miss2s83
private theorem miss2p82 : Away g2 miss2s82 :=
  awayCons (a := t82) (ts := miss2s83) ⟨⟨-1011,-259,-1028⟩,-10732176⟩ (by rfl) miss2p83
private def miss2s81 : List Block := t81 :: miss2s82
private theorem miss2p81 : Away g2 miss2s81 :=
  awayCons (a := t81) (ts := miss2s82) ⟨⟨0,2,-9⟩,-91728⟩ (by rfl) miss2p82
private def miss2s80 : List Block := t80 :: miss2s81
private theorem miss2p80 : Away g2 miss2s80 :=
  awayCons (a := t80) (ts := miss2s81) ⟨⟨49,205,-16⟩,-2660112⟩ (by rfl) miss2p81
private def miss2s79 : List Block := t79 :: miss2s80
private theorem miss2p79 : Away g2 miss2s79 :=
  awayCons (a := t79) (ts := miss2s80) ⟨⟨0,383,-131⟩,-6329232⟩ (by rfl) miss2p80
private def miss2s78 : List Block := t78 :: miss2s79
private theorem miss2p78 : Away g2 miss2s78 :=
  awayCons (a := t78) (ts := miss2s79) ⟨⟨0,7946,13357⟩,-17886960⟩ (by rfl) miss2p79
private def miss2s77 : List Block := t77 :: miss2s78
private theorem miss2p77 : Away g2 miss2s77 :=
  awayCons (a := t77) (ts := miss2s78) ⟨⟨1943,-441,-930⟩,-12092808⟩ (by rfl) miss2p78
private def miss2s76 : List Block := t76 :: miss2s77
private theorem miss2p76 : Away g2 miss2s76 :=
  awayCons (a := t76) (ts := miss2s77) ⟨⟨-9315,-35,2888⟩,-44854992⟩ (by rfl) miss2p77
private def miss2s75 : List Block := t75 :: miss2s76
private theorem miss2p75 : Away g2 miss2s75 :=
  awayCons (a := t75) (ts := miss2s76) ⟨⟨-159,1625,-1472⟩,-67511808⟩ (by rfl) miss2p76
private def miss2s74 : List Block := t74 :: miss2s75
private theorem miss2p74 : Away g2 miss2s74 :=
  awayCons (a := t74) (ts := miss2s75) ⟨⟨-118557,3283,2195⟩,-867379968⟩ (by rfl) miss2p75
private def miss2s73 : List Block := t73 :: miss2s74
private theorem miss2p73 : Away g2 miss2s73 :=
  awayCons (a := t73) (ts := miss2s74) ⟨⟨-6560,0,2049⟩,-31829616⟩ (by rfl) miss2p74
private def miss2s72 : List Block := t72 :: miss2s73
private theorem miss2p72 : Away g2 miss2s72 :=
  awayCons (a := t72) (ts := miss2s73) ⟨⟨-1324,-1484,-2095⟩,-24124464⟩ (by rfl) miss2p73
private def miss2s71 : List Block := t71 :: miss2s72
private theorem miss2p71 : Away g2 miss2s71 :=
  awayCons (a := t71) (ts := miss2s72) ⟨⟨-213,67,152⟩,-1375920⟩ (by rfl) miss2p72
private def miss2s70 : List Block := t70 :: miss2s71
private theorem miss2p70 : Away g2 miss2s70 :=
  awayCons (a := t70) (ts := miss2s71) ⟨⟨709,-791,-1242⟩,-3760848⟩ (by rfl) miss2p71
private def miss2s69 : List Block := t69 :: miss2s70
private theorem miss2p69 : Away g2 miss2s69 :=
  awayCons (a := t69) (ts := miss2s70) ⟨⟨-66769,-12537,-11241⟩,-373516416⟩ (by rfl) miss2p70
private def miss2s68 : List Block := t68 :: miss2s69
private theorem miss2p68 : Away g2 miss2s68 :=
  awayCons (a := t68) (ts := miss2s69) ⟨⟨-23,0,3⟩,-64974⟩ (by rfl) miss2p69
private def miss2s67 : List Block := t67 :: miss2s68
private theorem miss2p67 : Away g2 miss2s67 :=
  awayCons (a := t67) (ts := miss2s68) ⟨⟨-1840,0,163⟩,-11832912⟩ (by rfl) miss2p68
private def miss2s66 : List Block := t66 :: miss2s67
private theorem miss2p66 : Away g2 miss2s66 :=
  awayCons (a := t66) (ts := miss2s67) ⟨⟨0,2,-9⟩,-91728⟩ (by rfl) miss2p67
private def miss2s65 : List Block := t65 :: miss2s66
private theorem miss2p65 : Away g2 miss2s65 :=
  awayCons (a := t65) (ts := miss2s66) ⟨⟨0,-2,-13⟩,-91728⟩ (by rfl) miss2p66
private def miss2s64 : List Block := t64 :: miss2s65
private theorem miss2p64 : Away g2 miss2s64 :=
  awayCons (a := t64) (ts := miss2s65) ⟨⟨0,-109,-143⟩,-1009008⟩ (by rfl) miss2p65
private def miss2s63 : List Block := t63 :: miss2s64
private theorem miss2p63 : Away g2 miss2s63 :=
  awayCons (a := t63) (ts := miss2s64) ⟨⟨-59,-98,-181⟩,-2136498⟩ (by rfl) miss2p64
private def miss2s62 : List Block := t62 :: miss2s63
private theorem miss2p62 : Away g2 miss2s62 :=
  awayCons (a := t62) (ts := miss2s63) ⟨⟨0,-23,-19⟩,-57330⟩ (by rfl) miss2p63
private def miss2s61 : List Block := t61 :: miss2s62
private theorem miss2p61 : Away g2 miss2s61 :=
  awayCons (a := t61) (ts := miss2s62) ⟨⟨-1,7,-16⟩,-489216⟩ (by rfl) miss2p62
private def miss2s60 : List Block := t60 :: miss2s61
private theorem miss2p60 : Away g2 miss2s60 :=
  awayCons (a := t60) (ts := miss2s61) ⟨⟨17,56,55⟩,-240786⟩ (by rfl) miss2p61
private def miss2s59 : List Block := t59 :: miss2s60
private theorem miss2p59 : Away g2 miss2s59 :=
  awayCons (a := t59) (ts := miss2s60) ⟨⟨-359,343,-1005⟩,-22972768⟩ (by rfl) miss2p60
private def miss2s58 : List Block := t58 :: miss2s59
private theorem miss2p58 : Away g2 miss2s58 :=
  awayCons (a := t58) (ts := miss2s59) ⟨⟨-5,3,0⟩,-122304⟩ (by rfl) miss2p59
private def miss2s57 : List Block := t57 :: miss2s58
private theorem miss2p57 : Away g2 miss2s57 :=
  awayCons (a := t57) (ts := miss2s58) ⟨⟨-261,-901,-1028⟩,-5411952⟩ (by rfl) miss2p58
private def miss2s56 : List Block := t56 :: miss2s57
private theorem miss2p56 : Away g2 miss2s56 :=
  awayCons (a := t56) (ts := miss2s57) ⟨⟨2805,-247,-1472⟩,-26692848⟩ (by rfl) miss2p57
private def miss2s55 : List Block := t55 :: miss2s56
private theorem miss2p55 : Away g2 miss2s55 :=
  awayCons (a := t55) (ts := miss2s56) ⟨⟨-261,-2209,-2744⟩,-17520048⟩ (by rfl) miss2p56
private def miss2s54 : List Block := t54 :: miss2s55
private theorem miss2p54 : Away g2 miss2s54 :=
  awayCons (a := t54) (ts := miss2s55) ⟨⟨-245,423,-66⟩,-8163792⟩ (by rfl) miss2p55
private def miss2s53 : List Block := t53 :: miss2s54
private theorem miss2p53 : Away g2 miss2s53 :=
  awayCons (a := t53) (ts := miss2s54) ⟨⟨-59,-42,-27⟩,-271362⟩ (by rfl) miss2p54
private def miss2s52 : List Block := t52 :: miss2s53
private theorem miss2p52 : Away g2 miss2s52 :=
  awayCons (a := t52) (ts := miss2s53) ⟨⟨59,-21,-36⟩,-351624⟩ (by rfl) miss2p53
private def miss2s51 : List Block := t51 :: miss2s52
private theorem miss2p51 : Away g2 miss2s51 :=
  awayCons (a := t51) (ts := miss2s52) ⟨⟨-261,-845,-664⟩,-2843568⟩ (by rfl) miss2p52
private def miss2s50 : List Block := t50 :: miss2s51
private theorem miss2p50 : Away g2 miss2s50 :=
  awayCons (a := t50) (ts := miss2s51) ⟨⟨15,407,-452⟩,-17978688⟩ (by rfl) miss2p51
private def miss2s49 : List Block := t49 :: miss2s50
private theorem miss2p49 : Away g2 miss2s49 :=
  awayCons (a := t49) (ts := miss2s50) ⟨⟨-3979,2933,3046⟩,-47973744⟩ (by rfl) miss2p50
private def miss2s48 : List Block := t48 :: miss2s49
private theorem miss2p48 : Away g2 miss2s48 :=
  awayCons (a := t48) (ts := miss2s49) ⟨⟨92,-476,-1447⟩,-17611776⟩ (by rfl) miss2p49
private def miss2s47 : List Block := t47 :: miss2s48
private theorem miss2p47 : Away g2 miss2s47 :=
  awayCons (a := t47) (ts := miss2s48) ⟨⟨59,42,27⟩,-500682⟩ (by rfl) miss2p48
private def miss2s46 : List Block := t46 :: miss2s47
private theorem miss2p46 : Away g2 miss2s46 :=
  awayCons (a := t46) (ts := miss2s47) ⟨⟨115,42,-57⟩,-1998906⟩ (by rfl) miss2p47
private def miss2s45 : List Block := t45 :: miss2s46
private theorem miss2p45 : Away g2 miss2s45 :=
  awayCons (a := t45) (ts := miss2s46) ⟨⟨-59,-98,-181⟩,-2136498⟩ (by rfl) miss2p46
private def miss2s44 : List Block := t44 :: miss2s45
private theorem miss2p44 : Away g2 miss2s44 :=
  awayCons (a := t44) (ts := miss2s45) ⟨⟨0,-2,-13⟩,-91728⟩ (by rfl) miss2p45
private def miss2s43 : List Block := t43 :: miss2s44
private theorem miss2p43 : Away g2 miss2s43 :=
  awayCons (a := t43) (ts := miss2s44) ⟨⟨10929,665,-1298⟩,-59531472⟩ (by rfl) miss2p44
private def miss2s42 : List Block := t42 :: miss2s43
private theorem miss2p42 : Away g2 miss2s42 :=
  awayCons (a := t42) (ts := miss2s43) ⟨⟨15,1,-34⟩,-733824⟩ (by rfl) miss2p43
private def miss2s41 : List Block := t41 :: miss2s42
private theorem miss2p41 : Away g2 miss2s41 :=
  awayCons (a := t41) (ts := miss2s42) ⟨⟨245,-79,-992⟩,-7613424⟩ (by rfl) miss2p42
private def miss2s40 : List Block := t40 :: miss2s41
private theorem miss2p40 : Away g2 miss2s40 :=
  awayCons (a := t40) (ts := miss2s41) ⟨⟨627,2395,-2224⟩,-102001536⟩ (by rfl) miss2p41
private def miss2s39 : List Block := t39 :: miss2s40
private theorem miss2p39 : Away g2 miss2s39 :=
  awayCons (a := t39) (ts := miss2s40) ⟨⟨2,0,-3⟩,-64974⟩ (by rfl) miss2p40
private def miss2s38 : List Block := t38 :: miss2s39
private theorem miss2p38 : Away g2 miss2s38 :=
  awayCons (a := t38) (ts := miss2s39) ⟨⟨0,-23,-19⟩,-57330⟩ (by rfl) miss2p39
private def miss2s37 : List Block := t37 :: miss2s38
private theorem miss2p37 : Away g2 miss2s37 :=
  awayCons (a := t37) (ts := miss2s38) ⟨⟨213,7,-22⟩,-1009008⟩ (by rfl) miss2p38
private def miss2s36 : List Block := t36 :: miss2s37
private theorem miss2p36 : Away g2 miss2s36 :=
  awayCons (a := t36) (ts := miss2s37) ⟨⟨365,-247,-402⟩,-5411952⟩ (by rfl) miss2p37
private def miss2s35 : List Block := t35 :: miss2s36
private theorem miss2p35 : Away g2 miss2s35 :=
  awayCons (a := t35) (ts := miss2s36) ⟨⟨11,9,-2⟩,-91728⟩ (by rfl) miss2p36
private def miss2s34 : List Block := t34 :: miss2s35
private theorem miss2p34 : Away g2 miss2s34 :=
  awayCons (a := t34) (ts := miss2s35) ⟨⟨2,0,-3⟩,-53508⟩ (by rfl) miss2p35
private def miss2s33 : List Block := t33 :: miss2s34
private theorem miss2p33 : Away g2 miss2s33 :=
  awayCons (a := t33) (ts := miss2s34) ⟨⟨35,37,26⟩,-91728⟩ (by rfl) miss2p34
private def miss2s32 : List Block := t32 :: miss2s33
private theorem miss2p32 : Away g2 miss2s32 :=
  awayCons (a := t32) (ts := miss2s33) ⟨⟨-213,67,152⟩,-1375920⟩ (by rfl) miss2p33
private def miss2s31 : List Block := t31 :: miss2s32
private theorem miss2p31 : Away g2 miss2s31 :=
  awayCons (a := t31) (ts := miss2s32) ⟨⟨1469,-147,-513⟩,-9524424⟩ (by rfl) miss2p32
private def miss2s30 : List Block := t30 :: miss2s31
private theorem miss2p30 : Away g2 miss2s30 :=
  awayCons (a := t30) (ts := miss2s31) ⟨⟨1003,2968,2321⟩,-20122830⟩ (by rfl) miss2p31
private def miss2s29 : List Block := t29 :: miss2s30
private theorem miss2p29 : Away g2 miss2s29 :=
  awayCons (a := t29) (ts := miss2s30) ⟨⟨313,0,-116⟩,-3027024⟩ (by rfl) miss2p30
private def miss2s28 : List Block := t28 :: miss2s29
private theorem miss2p28 : Away g2 miss2s28 :=
  awayCons (a := t28) (ts := miss2s29) ⟨⟨0,-5,-23⟩,-91728⟩ (by rfl) miss2p29
private def miss2s27 : List Block := t27 :: miss2s28
private theorem miss2p27 : Away g2 miss2s27 :=
  awayCons (a := t27) (ts := miss2s28) ⟨⟨621,266,-200⟩,-9172800⟩ (by rfl) miss2p28
private def miss2s26 : List Block := t26 :: miss2s27
private theorem miss2p26 : Away g2 miss2s26 :=
  awayCons (a := t26) (ts := miss2s27) ⟨⟨-6187,889,737⟩,-51000768⟩ (by rfl) miss2p27
private def miss2s25 : List Block := t25 :: miss2s26
private theorem miss2p25 : Away g2 miss2s25 :=
  awayCons (a := t25) (ts := miss2s26) ⟨⟨-1,7,-16⟩,-489216⟩ (by rfl) miss2p26
private def miss2s24 : List Block := t24 :: miss2s25
private theorem miss2p24 : Away g2 miss2s24 :=
  awayCons (a := t24) (ts := miss2s25) ⟨⟨915,247,-216⟩,-7980336⟩ (by rfl) miss2p25
private def miss2s23 : List Block := t23 :: miss2s24
private theorem miss2p23 : Away g2 miss2s23 :=
  awayCons (a := t23) (ts := miss2s24) ⟨⟨-189,247,-72⟩,-2660112⟩ (by rfl) miss2p24
private def miss2s22 : List Block := t22 :: miss2s23
private theorem miss2p22 : Away g2 miss2s22 :=
  awayCons (a := t22) (ts := miss2s23) ⟨⟨35,-33,-44⟩,-91728⟩ (by rfl) miss2p23
private def miss2s21 : List Block := t21 :: miss2s22
private theorem miss2p21 : Away g2 miss2s21 :=
  awayCons (a := t21) (ts := miss2s22) ⟨⟨-59,-98,-181⟩,-2136498⟩ (by rfl) miss2p22
private def miss2s20 : List Block := t20 :: miss2s21
private theorem miss2p20 : Away g2 miss2s20 :=
  awayCons (a := t20) (ts := miss2s21) ⟨⟨1951,-273,-480⟩,-7995624⟩ (by rfl) miss2p21
private def miss2s19 : List Block := t19 :: miss2s20
private theorem miss2p19 : Away g2 miss2s19 :=
  awayCons (a := t19) (ts := miss2s20) ⟨⟨35,-9,-12⟩,-122304⟩ (by rfl) miss2p20
private def miss2s18 : List Block := t18 :: miss2s19
private theorem miss2p18 : Away g2 miss2s18 :=
  awayCons (a := t18) (ts := miss2s19) ⟨⟨-261,-1105,-1832⟩,-14768208⟩ (by rfl) miss2p19
private def miss2s17 : List Block := t17 :: miss2s18
private theorem miss2p17 : Away g2 miss2s17 :=
  awayCons (a := t17) (ts := miss2s18) ⟨⟨-19849,24983,21559⟩,-340494336⟩ (by rfl) miss2p18
private def miss2s16 : List Block := t16 :: miss2s17
private theorem miss2p16 : Away g2 miss2s16 :=
  awayCons (a := t16) (ts := miss2s17) ⟨⟨115,42,-57⟩,-1998906⟩ (by rfl) miss2p17
private def miss2s15 : List Block := t15 :: miss2s16
private theorem miss2p15 : Away g2 miss2s15 :=
  awayCons (a := t15) (ts := miss2s16) ⟨⟨23,0,-3⟩,-110838⟩ (by rfl) miss2p16
private def miss2s14 : List Block := t14 :: miss2s15
private theorem miss2p14 : Away g2 miss2s14 :=
  awayCons (a := t14) (ts := miss2s15) ⟨⟨2,0,-3⟩,-53508⟩ (by rfl) miss2p15
private def miss2s13 : List Block := t13 :: miss2s14
private theorem miss2p13 : Away g2 miss2s13 :=
  awayCons (a := t13) (ts := miss2s14) ⟨⟨1241,-147,-171⟩,-2117388⟩ (by rfl) miss2p14
private def miss2s12 : List Block := t12 :: miss2s13
private theorem miss2p12 : Away g2 miss2s12 :=
  awayCons (a := t12) (ts := miss2s13) ⟨⟨26175,-2821,-13982⟩,-243537840⟩ (by rfl) miss2p13
private def miss2s11 : List Block := t11 :: miss2s12
private theorem miss2p11 : Away g2 miss2s11 :=
  awayCons (a := t11) (ts := miss2s12) ⟨⟨23,-3,0⟩,-7644⟩ (by rfl) miss2p12
private def miss2s10 : List Block := t10 :: miss2s11
private theorem miss2p10 : Away g2 miss2s10 :=
  awayCons (a := t10) (ts := miss2s11) ⟨⟨843,-247,-314⟩,-4678128⟩ (by rfl) miss2p11
private def miss2s9 : List Block := t9 :: miss2s10
private theorem miss2p9 : Away g2 miss2s9 :=
  awayCons (a := t9) (ts := miss2s10) ⟨⟨7,-5,-16⟩,-91728⟩ (by rfl) miss2p10
private def miss2s8 : List Block := t8 :: miss2s9
private theorem miss2p8 : Away g2 miss2s8 :=
  awayCons (a := t8) (ts := miss2s9) ⟨⟨2,0,-3⟩,-53508⟩ (by rfl) miss2p9
private def miss2s7 : List Block := t7 :: miss2s8
private theorem miss2p7 : Away g2 miss2s7 :=
  awayCons (a := t7) (ts := miss2s8) ⟨⟨-213,-53,-16⟩,-733824⟩ (by rfl) miss2p8
private def miss2s6 : List Block := t6 :: miss2s7
private theorem miss2p6 : Away g2 miss2s6 :=
  awayCons (a := t6) (ts := miss2s7) ⟨⟨-213,275,-134⟩,-6145776⟩ (by rfl) miss2p7
private def miss2s5 : List Block := t5 :: miss2s6
private theorem miss2p5 : Away g2 miss2s5 :=
  awayCons (a := t5) (ts := miss2s6) ⟨⟨-649,31,-118⟩,-5411952⟩ (by rfl) miss2p6
private def miss2s4 : List Block := t4 :: miss2s5
private theorem miss2p4 : Away g2 miss2s4 :=
  awayCons (a := t4) (ts := miss2s5) ⟨⟨0,-23,-19⟩,-57330⟩ (by rfl) miss2p5
private def miss2s3 : List Block := t3 :: miss2s4
private theorem miss2p3 : Away g2 miss2s3 :=
  awayCons (a := t3) (ts := miss2s4) ⟨⟨-776,0,-1335⟩,-35590464⟩ (by rfl) miss2p4
private def miss2s2 : List Block := t2 :: miss2s3
private theorem miss2p2 : Away g2 miss2s2 :=
  awayCons (a := t2) (ts := miss2s3) ⟨⟨3,-1,-12⟩,-91728⟩ (by rfl) miss2p3
private def miss2s1 : List Block := t1 :: miss2s2
private theorem miss2p1 : Away g2 miss2s1 :=
  awayCons (a := t1) (ts := miss2s2) ⟨⟨0,2,-9⟩,-91728⟩ (by rfl) miss2p2
private def miss2s0 : List Block := t0 :: miss2s1
private theorem miss2p0 : Away g2 miss2s0 :=
  awayCons (a := t0) (ts := miss2s1) ⟨⟨23,0,-3⟩,-110838⟩ (by rfl) miss2p1

theorem away2 : Away g2 rest := miss2p0
#print axioms away2

end PolyHex.TileCert.P0
