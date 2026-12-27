import TileT1Data
import TileWitness

/-! Full parent and individual frustum covers for T1. -/
namespace PolyHex.TileCert.T1
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def fullS45 : List Block := t45 :: []
private theorem fullC45 : Certified parent full fullS45 :=
  certCons (a := t45) (xs := [])
    ⟨![[2,2,1,1],[5,5,0,8],[7,7,0,4],[3,5,0,4]],![some ⟨⟨0,1,0⟩,0⟩,none,none,none],![0,38,40,44]⟩ (by rfl) certNil
private def fullS44 : List Block := t44 :: fullS45
private theorem fullC44 : Certified parent full fullS44 :=
  certCons (a := t44) (xs := fullS45)
    ⟨![[2,2,1,1],[5,5,0,8],[5,3,0,4],[7,7,0,4]],![some ⟨⟨0,1,0⟩,0⟩,none,none,none],![0,36,45,34]⟩ (by rfl) fullC45
private def fullS43 : List Block := t43 :: fullS44
private theorem fullC43 : Certified parent full fullS43 :=
  certCons (a := t43) (xs := fullS44)
    ⟨![[2,2,1,1],[5,5,8,0],[3,5,4,0],[7,7,4,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,30,42,32]⟩ (by rfl) fullC44
private def fullS42 : List Block := t42 :: fullS43
private theorem fullC42 : Certified parent full fullS42 :=
  certCons (a := t42) (xs := fullS43)
    ⟨![[2,2,1,1],[5,5,8,0],[7,7,4,0],[5,3,4,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,28,26,43]⟩ (by rfl) fullC43
private def fullS41 : List Block := t41 :: fullS42
private theorem fullC41 : Certified parent full fullS41 :=
  certCons (a := t41) (xs := fullS42)
    ⟨![[2,2,1,1],[5,5,0,8],[3,5,2,2],[5,5,4,4]],![none,none,none,none],![25,33,35,40]⟩ (by rfl) fullC42
private def fullS40 : List Block := t40 :: fullS41
private theorem fullC40 : Certified parent full fullS40 :=
  certCons (a := t40) (xs := fullS41)
    ⟨![[2,2,1,1],[5,5,0,8],[3,5,0,4],[3,5,2,2]],![none,none,none,none],![23,38,41,45]⟩ (by rfl) fullC41
private def fullS39 : List Block := t39 :: fullS40
private theorem fullC39 : Certified parent full fullS39 :=
  certCons (a := t39) (xs := fullS40)
    ⟨![[2,2,1,1],[7,7,0,4],[7,7,2,2],[3,5,2,2]],![none,none,none,none],![15,31,38,37]⟩ (by rfl) fullC40
private def fullS38 : List Block := t38 :: fullS39
private theorem fullC38 : Certified parent full fullS38 :=
  certCons (a := t38) (xs := fullS39)
    ⟨![[2,2,1,1],[7,7,0,4],[3,5,2,2],[3,5,0,4]],![none,none,none,none],![14,40,45,39]⟩ (by rfl) fullC39
private def fullS37 : List Block := t37 :: fullS38
private theorem fullC37 : Certified parent full fullS37 :=
  certCons (a := t37) (xs := fullS38)
    ⟨![[2,2,1,1],[7,7,0,4],[5,3,2,2],[7,7,2,2]],![none,none,none,none],![8,29,39,36]⟩ (by rfl) fullC38
private def fullS36 : List Block := t36 :: fullS37
private theorem fullC36 : Certified parent full fullS36 :=
  certCons (a := t36) (xs := fullS37)
    ⟨![[2,2,1,1],[7,7,0,4],[5,3,0,4],[5,3,2,2]],![none,none,none,none],![7,34,37,44]⟩ (by rfl) fullC37
private def fullS35 : List Block := t35 :: fullS36
private theorem fullC35 : Certified parent full fullS35 :=
  certCons (a := t35) (xs := fullS36)
    ⟨![[2,2,1,1],[5,5,0,8],[5,5,4,4],[5,3,2,2]],![none,none,none,none],![24,27,34,41]⟩ (by rfl) fullC36
private def fullS34 : List Block := t34 :: fullS35
private theorem fullC34 : Certified parent full fullS34 :=
  certCons (a := t34) (xs := fullS35)
    ⟨![[2,2,1,1],[5,5,0,8],[5,3,2,2],[5,3,0,4]],![none,none,none,none],![22,36,44,35]⟩ (by rfl) fullC35
private def fullS33 : List Block := t33 :: fullS34
private theorem fullC33 : Certified parent full fullS33 :=
  certCons (a := t33) (xs := fullS34)
    ⟨![[2,2,1,1],[5,5,8,0],[5,5,4,4],[3,5,2,2]],![none,none,none,none],![21,41,32,27]⟩ (by rfl) fullC34
private def fullS32 : List Block := t32 :: fullS33
private theorem fullC32 : Certified parent full fullS32 :=
  certCons (a := t32) (xs := fullS33)
    ⟨![[2,2,1,1],[5,5,8,0],[3,5,2,2],[3,5,4,0]],![none,none,none,none],![19,30,43,33]⟩ (by rfl) fullC33
private def fullS31 : List Block := t31 :: fullS32
private theorem fullC31 : Certified parent full fullS31 :=
  certCons (a := t31) (xs := fullS32)
    ⟨![[2,2,1,1],[7,7,4,0],[3,5,2,2],[7,7,2,2]],![none,none,none,none],![13,39,29,30]⟩ (by rfl) fullC32
private def fullS30 : List Block := t30 :: fullS31
private theorem fullC30 : Certified parent full fullS30 :=
  certCons (a := t30) (xs := fullS31)
    ⟨![[2,2,1,1],[7,7,4,0],[3,5,4,0],[3,5,2,2]],![none,none,none,none],![12,32,31,43]⟩ (by rfl) fullC31
private def fullS29 : List Block := t29 :: fullS30
private theorem fullC29 : Certified parent full fullS29 :=
  certCons (a := t29) (xs := fullS30)
    ⟨![[2,2,1,1],[7,7,4,0],[7,7,2,2],[5,3,2,2]],![none,none,none,none],![6,37,28,31]⟩ (by rfl) fullC30
private def fullS28 : List Block := t28 :: fullS29
private theorem fullC28 : Certified parent full fullS28 :=
  certCons (a := t28) (xs := fullS29)
    ⟨![[2,2,1,1],[7,7,4,0],[5,3,2,2],[5,3,4,0]],![none,none,none,none],![5,26,42,29]⟩ (by rfl) fullC29
private def fullS27 : List Block := t27 :: fullS28
private theorem fullC27 : Certified parent full fullS27 :=
  certCons (a := t27) (xs := fullS28)
    ⟨![[2,2,1,1],[5,5,8,0],[5,3,2,2],[5,5,4,4]],![none,none,none,none],![20,35,33,26]⟩ (by rfl) fullC28
private def fullS26 : List Block := t26 :: fullS27
private theorem fullC26 : Certified parent full fullS26 :=
  certCons (a := t26) (xs := fullS27)
    ⟨![[2,2,1,1],[5,5,8,0],[5,3,4,0],[5,3,2,2]],![none,none,none,none],![18,28,27,42]⟩ (by rfl) fullC27
private def fullS25 : List Block := t25 :: fullS26
private theorem fullC25 : Certified parent full fullS25 :=
  certCons (a := t25) (xs := fullS26)
    ⟨![[0,0,0,1],[5,5,0,8],[5,5,4,4],[3,5,2,2]],![none,none,none,none],![41,17,23,24]⟩ (by rfl) fullC26
private def fullS24 : List Block := t24 :: fullS25
private theorem fullC24 : Certified parent full fullS24 :=
  certCons (a := t24) (xs := fullS25)
    ⟨![[5,5,0,8],[0,0,0,1],[5,5,4,4],[5,3,2,2]],![none,none,none,none],![16,35,22,25]⟩ (by rfl) fullC25
private def fullS23 : List Block := t23 :: fullS24
private theorem fullC23 : Certified parent full fullS23 :=
  certCons (a := t23) (xs := fullS24)
    ⟨![[5,5,0,8],[0,0,0,1],[3,5,0,4],[3,5,2,2]],![none,none,none,some ⟨⟨0,1,0⟩,0⟩],![11,40,25,0]⟩ (by rfl) fullC24
private def fullS22 : List Block := t22 :: fullS23
private theorem fullC22 : Certified parent full fullS22 :=
  certCons (a := t22) (xs := fullS23)
    ⟨![[0,0,0,1],[5,5,0,8],[5,3,0,4],[5,3,2,2]],![none,none,none,some ⟨⟨0,1,0⟩,0⟩],![34,4,24,0]⟩ (by rfl) fullC23
private def fullS21 : List Block := t21 :: fullS22
private theorem fullC21 : Certified parent full fullS21 :=
  certCons (a := t21) (xs := fullS22)
    ⟨![[5,5,8,0],[0,0,1,0],[5,5,4,4],[3,5,2,2]],![none,none,none,none],![17,33,19,20]⟩ (by rfl) fullC22
private def fullS20 : List Block := t20 :: fullS21
private theorem fullC20 : Certified parent full fullS20 :=
  certCons (a := t20) (xs := fullS21)
    ⟨![[0,0,1,0],[5,5,8,0],[5,5,4,4],[5,3,2,2]],![none,none,none,none],![27,16,18,21]⟩ (by rfl) fullC21
private def fullS19 : List Block := t19 :: fullS20
private theorem fullC19 : Certified parent full fullS19 :=
  certCons (a := t19) (xs := fullS20)
    ⟨![[0,0,1,0],[5,5,8,0],[3,5,4,0],[3,5,2,2]],![none,none,none,some ⟨⟨0,0,1⟩,0⟩],![32,10,21,0]⟩ (by rfl) fullC20
private def fullS18 : List Block := t18 :: fullS19
private theorem fullC18 : Certified parent full fullS18 :=
  certCons (a := t18) (xs := fullS19)
    ⟨![[5,5,8,0],[0,0,1,0],[5,3,4,0],[5,3,2,2]],![none,none,none,some ⟨⟨0,0,1⟩,0⟩],![3,26,20,0]⟩ (by rfl) fullC19
private def fullS17 : List Block := t17 :: fullS18
private theorem fullC17 : Certified parent full fullS17 :=
  certCons (a := t17) (xs := fullS18)
    ⟨![[0,0,1,0],[0,0,0,1],[5,5,4,4],[3,5,2,2]],![none,none,none,none],![25,21,9,16]⟩ (by rfl) fullC18
private def fullS16 : List Block := t16 :: fullS17
private theorem fullC16 : Certified parent full fullS16 :=
  certCons (a := t16) (xs := fullS17)
    ⟨![[0,0,0,1],[0,0,1,0],[5,5,4,4],[5,3,2,2]],![none,none,none,none],![20,24,2,17]⟩ (by rfl) fullC17
private def fullS15 : List Block := t15 :: fullS16
private theorem fullC15 : Certified parent full fullS15 :=
  certCons (a := t15) (xs := fullS16)
    ⟨![[7,7,0,4],[0,1,0,0],[7,7,2,2],[3,5,2,2]],![none,none,none,none],![13,39,14,1]⟩ (by rfl) fullC16
private def fullS14 : List Block := t14 :: fullS15
private theorem fullC14 : Certified parent full fullS14 :=
  certCons (a := t14) (xs := fullS15)
    ⟨![[0,1,0,0],[7,7,0,4],[3,5,0,4],[3,5,2,2]],![none,none,none,some ⟨⟨0,1,0⟩,0⟩],![38,11,15,0]⟩ (by rfl) fullC15
private def fullS13 : List Block := t13 :: fullS14
private theorem fullC13 : Certified parent full fullS13 :=
  certCons (a := t13) (xs := fullS14)
    ⟨![[0,1,0,0],[7,7,4,0],[7,7,2,2],[3,5,2,2]],![none,none,none,none],![31,15,12,0]⟩ (by rfl) fullC14
private def fullS12 : List Block := t12 :: fullS13
private theorem fullC12 : Certified parent full fullS12 :=
  certCons (a := t12) (xs := fullS13)
    ⟨![[7,7,4,0],[0,1,0,0],[3,5,4,0],[3,5,2,2]],![none,none,none,some ⟨⟨0,0,1⟩,0⟩],![10,30,13,0]⟩ (by rfl) fullC13
private def fullS11 : List Block := t11 :: fullS12
private theorem fullC11 : Certified parent full fullS11 :=
  certCons (a := t11) (xs := fullS12)
    ⟨![[0,0,0,1],[0,1,0,0],[3,5,0,4],[3,5,2,2]],![none,none,none,some ⟨⟨0,1,0⟩,0⟩],![14,23,9,0]⟩ (by rfl) fullC12
private def fullS10 : List Block := t10 :: fullS11
private theorem fullC10 : Certified parent full fullS10 :=
  certCons (a := t10) (xs := fullS11)
    ⟨![[0,1,0,0],[0,0,1,0],[3,5,4,0],[3,5,2,2]],![none,none,none,some ⟨⟨0,0,1⟩,0⟩],![19,12,9,0]⟩ (by rfl) fullC11
private def fullS9 : List Block := t9 :: fullS10
private theorem fullC9 : Certified parent full fullS9 :=
  certCons (a := t9) (xs := fullS10)
    ⟨![[0,0,1,0],[0,1,0,0],[0,0,0,1],[3,5,2,2]],![none,none,none,some ⟨⟨-1,-1,-1⟩,-36⟩],![11,17,10,0]⟩ (by rfl) fullC10
private def fullS8 : List Block := t8 :: fullS9
private theorem fullC8 : Certified parent full fullS8 :=
  certCons (a := t8) (xs := fullS9)
    ⟨![[7,7,0,4],[1,0,0,0],[5,3,2,2],[7,7,2,2]],![none,none,none,none],![6,37,1,7]⟩ (by rfl) fullC9
private def fullS7 : List Block := t7 :: fullS8
private theorem fullC7 : Certified parent full fullS7 :=
  certCons (a := t7) (xs := fullS8)
    ⟨![[1,0,0,0],[5,3,0,4],[7,7,0,4],[5,3,2,2]],![none,none,none,some ⟨⟨0,1,0⟩,0⟩],![36,8,4,0]⟩ (by rfl) fullC8
private def fullS6 : List Block := t6 :: fullS7
private theorem fullC6 : Certified parent full fullS6 :=
  certCons (a := t6) (xs := fullS7)
    ⟨![[1,0,0,0],[7,7,4,0],[5,3,2,2],[7,7,2,2]],![none,none,none,none],![29,8,0,5]⟩ (by rfl) fullC7
private def fullS5 : List Block := t5 :: fullS6
private theorem fullC5 : Certified parent full fullS5 :=
  certCons (a := t5) (xs := fullS6)
    ⟨![[5,3,4,0],[1,0,0,0],[7,7,4,0],[5,3,2,2]],![none,none,none,some ⟨⟨0,0,1⟩,0⟩],![6,28,3,0]⟩ (by rfl) fullC6
private def fullS4 : List Block := t4 :: fullS5
private theorem fullC4 : Certified parent full fullS4 :=
  certCons (a := t4) (xs := fullS5)
    ⟨![[1,0,0,0],[0,0,0,1],[5,3,0,4],[5,3,2,2]],![none,none,none,some ⟨⟨0,1,0⟩,0⟩],![22,7,2,0]⟩ (by rfl) fullC5
private def fullS3 : List Block := t3 :: fullS4
private theorem fullC3 : Certified parent full fullS3 :=
  certCons (a := t3) (xs := fullS4)
    ⟨![[0,0,1,0],[1,0,0,0],[5,3,4,0],[5,3,2,2]],![none,none,none,some ⟨⟨0,0,1⟩,0⟩],![5,18,2,0]⟩ (by rfl) fullC4
private def fullS2 : List Block := t2 :: fullS3
private theorem fullC2 : Certified parent full fullS2 :=
  certCons (a := t2) (xs := fullS3)
    ⟨![[1,0,0,0],[0,0,1,0],[0,0,0,1],[5,3,2,2]],![none,none,none,some ⟨⟨1,0,0⟩,0⟩],![16,4,3,0]⟩ (by rfl) fullC3
private def fullS1 : List Block := t1 :: fullS2
private theorem fullC1 : Certified parent full fullS1 :=
  certCons (a := t1) (xs := fullS2)
    ⟨![[0,1,0,0],[1,0,0,0],[7,7,0,4],[7,7,2,2]],![none,none,none,some ⟨⟨0,1,0⟩,0⟩],![8,15,0,0]⟩ (by rfl) fullC2
private def fullS0 : List Block := t0 :: fullS1
private theorem fullC0 : Certified parent full fullS0 :=
  certCons (a := t0) (xs := fullS1)
    ⟨![[1,0,0,0],[0,1,0,0],[7,7,4,0],[7,7,2,2]],![none,none,none,some ⟨⟨0,0,1⟩,0⟩],![13,6,1,0]⟩ (by rfl) fullC1

theorem full_cert : Certified parent full full := fullC0

private def cone0S45 : List Block := t45 :: []
private theorem cone0C45 : Certified band0 cone0 cone0S45 :=
  certCons (a := t45) (xs := [])
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],![some ⟨⟨0,1,0⟩,0⟩,none,none,none],![0,12,14,18]⟩ (by rfl) certNil
private def cone0S44 : List Block := t44 :: cone0S45
private theorem cone0C44 : Certified band0 cone0 cone0S44 :=
  certCons (a := t44) (xs := cone0S45)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0]],![some ⟨⟨0,1,0⟩,0⟩,none,none,none],![0,10,19,8]⟩ (by rfl) cone0C45
private def cone0S43 : List Block := t43 :: cone0S44
private theorem cone0C43 : Certified band0 cone0 cone0S43 :=
  certCons (a := t43) (xs := cone0S44)
    ⟨![[1,0,4,0,3,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,4,16,6]⟩ (by rfl) cone0C44
private def cone0S42 : List Block := t42 :: cone0S43
private theorem cone0C42 : Certified band0 cone0 cone0S42 :=
  certCons (a := t42) (xs := cone0S43)
    ⟨![[1,0,4,0,3,0,0,0],[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,2,0,17]⟩ (by rfl) cone0C43
private def cone0S41 : List Block := t41 :: cone0S42
private theorem cone0C41 : Certified band0 cone0 cone0S41 :=
  certCons (a := t41) (xs := cone0S42)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1],[1,0,0,0,1,0,0,0]],![some ⟨⟨-4,-5,-5⟩,-120⟩,none,none,none],![0,7,9,14]⟩ (by rfl) cone0C42
private def cone0S40 : List Block := t40 :: cone0S41
private theorem cone0C40 : Certified band0 cone0 cone0S40 :=
  certCons (a := t40) (xs := cone0S41)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,1,0,0,0,1]],![some ⟨⟨-4,-5,-5⟩,-120⟩,none,none,none],![0,12,15,19]⟩ (by rfl) cone0C41
private def cone0S39 : List Block := t39 :: cone0S40
private theorem cone0C39 : Certified band0 cone0 cone0S39 :=
  certCons (a := t39) (xs := cone0S40)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-4,1,1⟩,-48⟩,none,none,none],![0,5,12,11]⟩ (by rfl) cone0C40
private def cone0S38 : List Block := t38 :: cone0S39
private theorem cone0C38 : Certified band0 cone0 cone0S38 :=
  certCons (a := t38) (xs := cone0S39)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]],![some ⟨⟨-4,1,1⟩,-48⟩,none,none,none],![0,14,19,13]⟩ (by rfl) cone0C39
private def cone0S37 : List Block := t37 :: cone0S38
private theorem cone0C37 : Certified band0 cone0 cone0S37 :=
  certCons (a := t37) (xs := cone0S38)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,0,0,1,0],[0,1,0,0,0,1,0,0],[0,0,1,0,0,0,1,0]],![some ⟨⟨4,5,5⟩,96⟩,none,none,none],![0,3,13,10]⟩ (by rfl) cone0C38
private def cone0S36 : List Block := t36 :: cone0S37
private theorem cone0C36 : Certified band0 cone0 cone0S36 :=
  certCons (a := t36) (xs := cone0S37)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨4,5,5⟩,96⟩,none,none,none],![0,8,11,18]⟩ (by rfl) cone0C37
private def cone0S35 : List Block := t35 :: cone0S36
private theorem cone0C35 : Certified band0 cone0 cone0S35 :=
  certCons (a := t35) (xs := cone0S36)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨4,-1,-1⟩,24⟩,none,none,none],![0,1,8,15]⟩ (by rfl) cone0C36
private def cone0S34 : List Block := t34 :: cone0S35
private theorem cone0C34 : Certified band0 cone0 cone0S34 :=
  certCons (a := t34) (xs := cone0S35)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0],[0,0,0,0,0,1,0,0]],![some ⟨⟨4,-1,-1⟩,24⟩,none,none,none],![0,10,18,9]⟩ (by rfl) cone0C35
private def cone0S33 : List Block := t33 :: cone0S34
private theorem cone0C33 : Certified band0 cone0 cone0S33 :=
  certCons (a := t33) (xs := cone0S34)
    ⟨![[1,0,4,0,3,0,0,0],[1,0,0,0,0,0,0,0],[1,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-4,-5,-5⟩,-120⟩,none,none,none],![0,15,6,1]⟩ (by rfl) cone0C34
private def cone0S32 : List Block := t32 :: cone0S33
private theorem cone0C32 : Certified band0 cone0 cone0S32 :=
  certCons (a := t32) (xs := cone0S33)
    ⟨![[1,0,4,0,3,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,0,1,0,0,0,0]],![some ⟨⟨-4,-5,-5⟩,-120⟩,none,none,none],![0,4,17,7]⟩ (by rfl) cone0C33
private def cone0S31 : List Block := t31 :: cone0S32
private theorem cone0C31 : Certified band0 cone0 cone0S31 :=
  certCons (a := t31) (xs := cone0S32)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,1,0,0,0,1,0]],![some ⟨⟨-4,1,1⟩,-48⟩,none,none,none],![0,13,3,4]⟩ (by rfl) cone0C32
private def cone0S30 : List Block := t30 :: cone0S31
private theorem cone0C30 : Certified band0 cone0 cone0S30 :=
  certCons (a := t30) (xs := cone0S31)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-4,1,1⟩,-48⟩,none,none,none],![0,6,5,17]⟩ (by rfl) cone0C31
private def cone0S29 : List Block := t29 :: cone0S30
private theorem cone0C29 : Certified band0 cone0 cone0S29 :=
  certCons (a := t29) (xs := cone0S30)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,1,0,0,0,0,0],[0,0,1,0,0,0,1,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨4,5,5⟩,96⟩,none,none,none],![0,11,2,5]⟩ (by rfl) cone0C30
private def cone0S28 : List Block := t28 :: cone0S29
private theorem cone0C28 : Certified band0 cone0 cone0S28 :=
  certCons (a := t28) (xs := cone0S29)
    ⟨![[1,0,4,0,3,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨4,5,5⟩,96⟩,none,none,none],![0,0,16,3]⟩ (by rfl) cone0C29
private def cone0S27 : List Block := t27 :: cone0S28
private theorem cone0C27 : Certified band0 cone0 cone0S27 :=
  certCons (a := t27) (xs := cone0S28)
    ⟨![[1,0,4,0,3,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0],[1,0,0,0,1,0,0,0]],![some ⟨⟨4,-1,-1⟩,24⟩,none,none,none],![0,9,7,0]⟩ (by rfl) cone0C28
private def cone0S26 : List Block := t26 :: cone0S27
private theorem cone0C26 : Certified band0 cone0 cone0S26 :=
  certCons (a := t26) (xs := cone0S27)
    ⟨![[1,0,4,0,3,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨4,-1,-1⟩,24⟩,none,none,none],![0,2,1,16]⟩ (by rfl) cone0C27

theorem cone0_cert : Certified band0 cone0 cone0 := cone0C26

#print axioms full_cert
#print axioms cone0_cert
end PolyHex.TileCert.T1
