import TileT1Data
import TileCorners

/-! Two sample points outside the retained union for T1. -/
namespace PolyHex.TileCert.T1
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def miss1s25 : List Block := t25 :: []
private theorem miss1p25 : Away g1 miss1s25 :=
  awayCons (a := t25) (ts := []) ⟨⟨6,10,5⟩,180⟩ (by rfl) awayNil
private def miss1s24 : List Block := t24 :: miss1s25
private theorem miss1p24 : Away g1 miss1s24 :=
  awayCons (a := t24) (ts := miss1s25) ⟨⟨4,-1,-1⟩,24⟩ (by rfl) miss1p25
private def miss1s23 : List Block := t23 :: miss1s24
private theorem miss1p23 : Away g1 miss1s23 :=
  awayCons (a := t23) (ts := miss1s24) ⟨⟨-2,0,-1⟩,-36⟩ (by rfl) miss1p24
private def miss1s22 : List Block := t22 :: miss1s23
private theorem miss1p22 : Away g1 miss1s22 :=
  awayCons (a := t22) (ts := miss1s23) ⟨⟨2,2,1⟩,36⟩ (by rfl) miss1p23
private def miss1s21 : List Block := t21 :: miss1s22
private theorem miss1p21 : Away g1 miss1s21 :=
  awayCons (a := t21) (ts := miss1s22) ⟨⟨-4,-5,-5⟩,-120⟩ (by rfl) miss1p22
private def miss1s20 : List Block := t20 :: miss1s21
private theorem miss1p20 : Away g1 miss1s20 :=
  awayCons (a := t20) (ts := miss1s21) ⟨⟨4,-1,-1⟩,24⟩ (by rfl) miss1p21
private def miss1s19 : List Block := t19 :: miss1s20
private theorem miss1p19 : Away g1 miss1s19 :=
  awayCons (a := t19) (ts := miss1s20) ⟨⟨-4,-5,-5⟩,-120⟩ (by rfl) miss1p20
private def miss1s18 : List Block := t18 :: miss1s19
private theorem miss1p18 : Away g1 miss1s18 :=
  awayCons (a := t18) (ts := miss1s19) ⟨⟨4,-1,-1⟩,24⟩ (by rfl) miss1p19
private def miss1s17 : List Block := t17 :: miss1s18
private theorem miss1p17 : Away g1 miss1s17 :=
  awayCons (a := t17) (ts := miss1s18) ⟨⟨-6,-5,-10⟩,-180⟩ (by rfl) miss1p18
private def miss1s16 : List Block := t16 :: miss1s17
private theorem miss1p16 : Away g1 miss1s16 :=
  awayCons (a := t16) (ts := miss1s17) ⟨⟨6,1,-4⟩,36⟩ (by rfl) miss1p17
private def miss1s15 : List Block := t15 :: miss1s16
private theorem miss1p15 : Away g1 miss1s15 :=
  awayCons (a := t15) (ts := miss1s16) ⟨⟨-4,1,1⟩,-48⟩ (by rfl) miss1p16
private def miss1s14 : List Block := t14 :: miss1s15
private theorem miss1p14 : Away g1 miss1s14 :=
  awayCons (a := t14) (ts := miss1s15) ⟨⟨-4,-3,-11⟩,-144⟩ (by rfl) miss1p15
private def miss1s13 : List Block := t13 :: miss1s14
private theorem miss1p13 : Away g1 miss1s13 :=
  awayCons (a := t13) (ts := miss1s14) ⟨⟨4,11,3⟩,144⟩ (by rfl) miss1p14
private def miss1s12 : List Block := t12 :: miss1s13
private theorem miss1p12 : Away g1 miss1s12 :=
  awayCons (a := t12) (ts := miss1s13) ⟨⟨-4,1,1⟩,-48⟩ (by rfl) miss1p13
private def miss1s11 : List Block := t11 :: miss1s12
private theorem miss1p11 : Away g1 miss1s11 :=
  awayCons (a := t11) (ts := miss1s12) ⟨⟨2,5,2⟩,72⟩ (by rfl) miss1p12
private def miss1s10 : List Block := t10 :: miss1s11
private theorem miss1p10 : Away g1 miss1s10 :=
  awayCons (a := t10) (ts := miss1s11) ⟨⟨-4,-7,-7⟩,-144⟩ (by rfl) miss1p11
private def miss1s9 : List Block := t9 :: miss1s10
private theorem miss1p9 : Away g1 miss1s9 :=
  awayCons (a := t9) (ts := miss1s10) ⟨⟨-2,-2,-5⟩,-72⟩ (by rfl) miss1p10
private def miss1s8 : List Block := t8 :: miss1s9
private theorem miss1p8 : Away g1 miss1s8 :=
  awayCons (a := t8) (ts := miss1s9) ⟨⟨4,5,5⟩,96⟩ (by rfl) miss1p9
private def miss1s7 : List Block := t7 :: miss1s8
private theorem miss1p7 : Away g1 miss1s7 :=
  awayCons (a := t7) (ts := miss1s8) ⟨⟨4,1,-7⟩,0⟩ (by rfl) miss1p8
private def miss1s6 : List Block := t6 :: miss1s7
private theorem miss1p6 : Away g1 miss1s6 :=
  awayCons (a := t6) (ts := miss1s7) ⟨⟨-4,7,-1⟩,0⟩ (by rfl) miss1p7
private def miss1s5 : List Block := t5 :: miss1s6
private theorem miss1p5 : Away g1 miss1s5 :=
  awayCons (a := t5) (ts := miss1s6) ⟨⟨4,5,5⟩,96⟩ (by rfl) miss1p6
private def miss1s4 : List Block := t4 :: miss1s5
private theorem miss1p4 : Away g1 miss1s4 :=
  awayCons (a := t4) (ts := miss1s5) ⟨⟨-2,3,0⟩,0⟩ (by rfl) miss1p5
private def miss1s3 : List Block := t3 :: miss1s4
private theorem miss1p3 : Away g1 miss1s3 :=
  awayCons (a := t3) (ts := miss1s4) ⟨⟨8,3,3⟩,108⟩ (by rfl) miss1p4
private def miss1s2 : List Block := t2 :: miss1s3
private theorem miss1p2 : Away g1 miss1s2 :=
  awayCons (a := t2) (ts := miss1s3) ⟨⟨2,0,-3⟩,0⟩ (by rfl) miss1p3
private def miss1s1 : List Block := t1 :: miss1s2
private theorem miss1p1 : Away g1 miss1s1 :=
  awayCons (a := t1) (ts := miss1s2) ⟨⟨0,1,-1⟩,0⟩ (by rfl) miss1p2
private def miss1s0 : List Block := t0 :: miss1s1
private theorem miss1p0 : Away g1 miss1s0 :=
  awayCons (a := t0) (ts := miss1s1) ⟨⟨-4,7,7⟩,0⟩ (by rfl) miss1p1

theorem away1 : Away g1 rest := miss1p0
#print axioms away1

private def miss2s25 : List Block := t25 :: []
private theorem miss2p25 : Away g2 miss2s25 :=
  awayCons (a := t25) (ts := []) ⟨⟨-4,-5,-5⟩,-120⟩ (by rfl) awayNil
private def miss2s24 : List Block := t24 :: miss2s25
private theorem miss2p24 : Away g2 miss2s24 :=
  awayCons (a := t24) (ts := miss2s25) ⟨⟨4,-1,-1⟩,24⟩ (by rfl) miss2p25
private def miss2s23 : List Block := t23 :: miss2s24
private theorem miss2p23 : Away g2 miss2s23 :=
  awayCons (a := t23) (ts := miss2s24) ⟨⟨-4,-5,-5⟩,-120⟩ (by rfl) miss2p24
private def miss2s22 : List Block := t22 :: miss2s23
private theorem miss2p22 : Away g2 miss2s22 :=
  awayCons (a := t22) (ts := miss2s23) ⟨⟨4,-1,-1⟩,24⟩ (by rfl) miss2p23
private def miss2s21 : List Block := t21 :: miss2s22
private theorem miss2p21 : Away g2 miss2s21 :=
  awayCons (a := t21) (ts := miss2s22) ⟨⟨-4,-5,-5⟩,-120⟩ (by rfl) miss2p22
private def miss2s20 : List Block := t20 :: miss2s21
private theorem miss2p20 : Away g2 miss2s20 :=
  awayCons (a := t20) (ts := miss2s21) ⟨⟨-6,-1,4⟩,-36⟩ (by rfl) miss2p21
private def miss2s19 : List Block := t19 :: miss2s20
private theorem miss2p19 : Away g2 miss2s19 :=
  awayCons (a := t19) (ts := miss2s20) ⟨⟨-2,-1,0⟩,-36⟩ (by rfl) miss2p20
private def miss2s18 : List Block := t18 :: miss2s19
private theorem miss2p18 : Away g2 miss2s18 :=
  awayCons (a := t18) (ts := miss2s19) ⟨⟨2,1,2⟩,36⟩ (by rfl) miss2p19
private def miss2s17 : List Block := t17 :: miss2s18
private theorem miss2p17 : Away g2 miss2s17 :=
  awayCons (a := t17) (ts := miss2s18) ⟨⟨-6,-10,-5⟩,-180⟩ (by rfl) miss2p18
private def miss2s16 : List Block := t16 :: miss2s17
private theorem miss2p16 : Away g2 miss2s16 :=
  awayCons (a := t16) (ts := miss2s17) ⟨⟨6,-4,1⟩,36⟩ (by rfl) miss2p17
private def miss2s15 : List Block := t15 :: miss2s16
private theorem miss2p15 : Away g2 miss2s15 :=
  awayCons (a := t15) (ts := miss2s16) ⟨⟨4,3,11⟩,144⟩ (by rfl) miss2p16
private def miss2s14 : List Block := t14 :: miss2s15
private theorem miss2p14 : Away g2 miss2s14 :=
  awayCons (a := t14) (ts := miss2s15) ⟨⟨-4,1,1⟩,-48⟩ (by rfl) miss2p15
private def miss2s13 : List Block := t13 :: miss2s14
private theorem miss2p13 : Away g2 miss2s13 :=
  awayCons (a := t13) (ts := miss2s14) ⟨⟨0,-1,1⟩,0⟩ (by rfl) miss2p14
private def miss2s12 : List Block := t12 :: miss2s13
private theorem miss2p12 : Away g2 miss2s12 :=
  awayCons (a := t12) (ts := miss2s13) ⟨⟨-4,-11,-3⟩,-144⟩ (by rfl) miss2p13
private def miss2s11 : List Block := t11 :: miss2s12
private theorem miss2p11 : Away g2 miss2s11 :=
  awayCons (a := t11) (ts := miss2s12) ⟨⟨-8,-5,-5⟩,-180⟩ (by rfl) miss2p12
private def miss2s10 : List Block := t10 :: miss2s11
private theorem miss2p10 : Away g2 miss2s10 :=
  awayCons (a := t10) (ts := miss2s11) ⟨⟨2,2,5⟩,72⟩ (by rfl) miss2p11
private def miss2s9 : List Block := t9 :: miss2s10
private theorem miss2p9 : Away g2 miss2s9 :=
  awayCons (a := t9) (ts := miss2s10) ⟨⟨-8,-5,-5⟩,-180⟩ (by rfl) miss2p10
private def miss2s8 : List Block := t8 :: miss2s9
private theorem miss2p8 : Away g2 miss2s8 :=
  awayCons (a := t8) (ts := miss2s9) ⟨⟨-4,-1,7⟩,0⟩ (by rfl) miss2p9
private def miss2s7 : List Block := t7 :: miss2s8
private theorem miss2p7 : Away g2 miss2s7 :=
  awayCons (a := t7) (ts := miss2s8) ⟨⟨4,5,5⟩,96⟩ (by rfl) miss2p8
private def miss2s6 : List Block := t6 :: miss2s7
private theorem miss2p6 : Away g2 miss2s6 :=
  awayCons (a := t6) (ts := miss2s7) ⟨⟨0,-1,1⟩,0⟩ (by rfl) miss2p7
private def miss2s5 : List Block := t5 :: miss2s6
private theorem miss2p5 : Away g2 miss2s5 :=
  awayCons (a := t5) (ts := miss2s6) ⟨⟨4,5,5⟩,96⟩ (by rfl) miss2p6
private def miss2s4 : List Block := t4 :: miss2s5
private theorem miss2p4 : Away g2 miss2s4 :=
  awayCons (a := t4) (ts := miss2s5) ⟨⟨4,-3,-3⟩,0⟩ (by rfl) miss2p5
private def miss2s3 : List Block := t3 :: miss2s4
private theorem miss2p3 : Away g2 miss2s3 :=
  awayCons (a := t3) (ts := miss2s4) ⟨⟨-2,0,3⟩,0⟩ (by rfl) miss2p4
private def miss2s2 : List Block := t2 :: miss2s3
private theorem miss2p2 : Away g2 miss2s2 :=
  awayCons (a := t2) (ts := miss2s3) ⟨⟨2,-3,0⟩,0⟩ (by rfl) miss2p3
private def miss2s1 : List Block := t1 :: miss2s2
private theorem miss2p1 : Away g2 miss2s1 :=
  awayCons (a := t1) (ts := miss2s2) ⟨⟨4,11,11⟩,144⟩ (by rfl) miss2p2
private def miss2s0 : List Block := t0 :: miss2s1
private theorem miss2p0 : Away g2 miss2s0 :=
  awayCons (a := t0) (ts := miss2s1) ⟨⟨0,-1,1⟩,0⟩ (by rfl) miss2p1

theorem away2 : Away g2 rest := miss2p0
#print axioms away2

end PolyHex.TileCert.T1
