import TileP0Data
import TileWitness

/-! Full parent and individual frustum covers for P0. -/
namespace PolyHex.TileCert.P0
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def fullS181 : List Block := t181 :: []
private theorem fullC181 : Certified parent full fullS181 :=
  certCons (a := t181) (xs := [])
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[4,7,0,0,7],[4,3,0,0,5]],![some ⟨⟨0,1,-1⟩,-45864⟩,none,none,none],![0,174,176,180]⟩ (by rfl) certNil
private def fullS180 : List Block := t180 :: fullS181
private theorem fullC180 : Certified parent full fullS180 :=
  certCons (a := t180) (xs := fullS181)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[4,5,0,0,3],[4,7,0,0,7]],![some ⟨⟨0,1,-1⟩,-45864⟩,none,none,none],![0,172,181,170]⟩ (by rfl) fullC181
private def fullS179 : List Block := t179 :: fullS180
private theorem fullC179 : Certified parent full fullS179 :=
  certCons (a := t179) (xs := fullS180)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[297,256,57,0,566],[559,1282,135,0,1552]],![none,none,none,none],![161,166,178,168]⟩ (by rfl) fullC180
private def fullS178 : List Block := t178 :: fullS179
private theorem fullC178 : Certified parent full fullS178 :=
  certCons (a := t178) (xs := fullS179)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[559,1282,135,0,1552],[267,440,75,0,394]],![none,none,none,none],![160,164,162,179]⟩ (by rfl) fullC179
private def fullS177 : List Block := t177 :: fullS178
private theorem fullC177 : Certified parent full fullS177 :=
  certCons (a := t177) (xs := fullS178)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[689,550,57,0,1056],[2701,1786,261,0,2308]],![none,none,none,none],![8,169,171,176]⟩ (by rfl) fullC178
private def fullS176 : List Block := t176 :: fullS177
private theorem fullC176 : Certified parent full fullS176 :=
  certCons (a := t176) (xs := fullS177)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[4,3,0,0,5],[689,550,57,0,1056]],![none,none,none,none],![77,174,177,181]⟩ (by rfl) fullC177
private def fullS175 : List Block := t175 :: fullS176
private theorem fullC175 : Certified parent full fullS175 :=
  certCons (a := t175) (xs := fullS176)
    ⟨![[337,370,33,0,436],[4,7,0,0,7],[1343,2654,135,0,2924],[689,550,57,0,1056]],![none,none,none,none],![25,167,174,173]⟩ (by rfl) fullC176
private def fullS174 : List Block := t174 :: fullS175
private theorem fullC174 : Certified parent full fullS174 :=
  certCons (a := t174) (xs := fullS175)
    ⟨![[337,370,33,0,436],[4,7,0,0,7],[689,550,57,0,1056],[4,3,0,0,5]],![none,none,none,none],![40,176,181,175]⟩ (by rfl) fullC175
private def fullS173 : List Block := t173 :: fullS174
private theorem fullC173 : Certified parent full fullS173 :=
  certCons (a := t173) (xs := fullS174)
    ⟨![[337,370,33,0,436],[4,7,0,0,7],[659,930,75,0,688],[1343,2654,135,0,2924]],![none,none,none,none],![99,165,175,172]⟩ (by rfl) fullC174
private def fullS172 : List Block := t172 :: fullS173
private theorem fullC172 : Certified parent full fullS172 :=
  certCons (a := t172) (xs := fullS173)
    ⟨![[337,370,33,0,436],[4,7,0,0,7],[4,5,0,0,3],[659,930,75,0,688]],![none,none,none,none],![58,170,173,180]⟩ (by rfl) fullC173
private def fullS171 : List Block := t171 :: fullS172
private theorem fullC171 : Certified parent full fullS171 :=
  certCons (a := t171) (xs := fullS172)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[2701,1786,261,0,2308],[659,930,75,0,688]],![none,none,none,none],![98,163,170,177]⟩ (by rfl) fullC172
private def fullS170 : List Block := t170 :: fullS171
private theorem fullC170 : Certified parent full fullS170 :=
  certCons (a := t170) (xs := fullS171)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[659,930,75,0,688],[4,5,0,0,3]],![none,none,none,none],![85,172,180,171]⟩ (by rfl) fullC171
private def fullS169 : List Block := t169 :: fullS170
private theorem fullC169 : Certified parent full fullS169 :=
  certCons (a := t169) (xs := fullS170)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[2701,1786,261,0,2308],[689,550,57,0,1056]],![none,none,none,none],![34,177,168,163]⟩ (by rfl) fullC170
private def fullS168 : List Block := t168 :: fullS169
private theorem fullC168 : Certified parent full fullS168 :=
  certCons (a := t168) (xs := fullS169)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[689,550,57,0,1056],[297,256,57,0,566]],![none,none,none,none],![46,166,179,169]⟩ (by rfl) fullC169
private def fullS167 : List Block := t167 :: fullS168
private theorem fullC167 : Certified parent full fullS167 :=
  certCons (a := t167) (xs := fullS168)
    ⟨![[337,370,33,0,436],[559,1282,135,0,1552],[689,550,57,0,1056],[1343,2654,135,0,2924]],![none,none,none,none],![75,175,165,166]⟩ (by rfl) fullC168
private def fullS166 : List Block := t166 :: fullS167
private theorem fullC166 : Certified parent full fullS166 :=
  certCons (a := t166) (xs := fullS167)
    ⟨![[337,370,33,0,436],[559,1282,135,0,1552],[297,256,57,0,566],[689,550,57,0,1056]],![none,none,none,none],![61,168,167,179]⟩ (by rfl) fullC167
private def fullS165 : List Block := t165 :: fullS166
private theorem fullC165 : Certified parent full fullS165 :=
  certCons (a := t165) (xs := fullS166)
    ⟨![[337,370,33,0,436],[559,1282,135,0,1552],[1343,2654,135,0,2924],[659,930,75,0,688]],![none,none,none,none],![50,173,164,167]⟩ (by rfl) fullC166
private def fullS164 : List Block := t164 :: fullS165
private theorem fullC164 : Certified parent full fullS164 :=
  certCons (a := t164) (xs := fullS165)
    ⟨![[337,370,33,0,436],[559,1282,135,0,1552],[659,930,75,0,688],[267,440,75,0,394]],![none,none,none,none],![91,162,178,165]⟩ (by rfl) fullC165
private def fullS163 : List Block := t163 :: fullS164
private theorem fullC163 : Certified parent full fullS163 :=
  certCons (a := t163) (xs := fullS164)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[659,930,75,0,688],[2701,1786,261,0,2308]],![none,none,none,none],![94,171,169,162]⟩ (by rfl) fullC164
private def fullS162 : List Block := t162 :: fullS163
private theorem fullC162 : Certified parent full fullS162 :=
  certCons (a := t162) (xs := fullS163)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[267,440,75,0,394],[659,930,75,0,688]],![none,none,none,none],![93,164,163,178]⟩ (by rfl) fullC163
private def fullS161 : List Block := t161 :: fullS162
private theorem fullC161 : Certified parent full fullS161 :=
  certCons (a := t161) (xs := fullS162)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[559,1282,135,0,1552],[297,256,57,0,566]],![none,none,none,none],![179,154,156,160]⟩ (by rfl) fullC162
private def fullS160 : List Block := t160 :: fullS161
private theorem fullC160 : Certified parent full fullS160 :=
  certCons (a := t160) (xs := fullS161)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[267,440,75,0,394],[559,1282,135,0,1552]],![none,none,none,none],![178,152,161,150]⟩ (by rfl) fullC161
private def fullS159 : List Block := t159 :: fullS160
private theorem fullC159 : Certified parent full fullS159 :=
  certCons (a := t159) (xs := fullS160)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[51,22,21,0,74],[137,86,105,0,176]],![none,none,none,none],![141,146,158,148]⟩ (by rfl) fullC160
private def fullS158 : List Block := t158 :: fullS159
private theorem fullC158 : Certified parent full fullS158 :=
  certCons (a := t158) (xs := fullS159)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[137,86,105,0,176],[163,106,105,0,130]],![none,none,none,none],![140,144,142,159]⟩ (by rfl) fullC159
private def fullS157 : List Block := t157 :: fullS158
private theorem fullC157 : Certified parent full fullS157 :=
  certCons (a := t157) (xs := fullS158)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[327,205,102,0,542],[1193,704,351,0,1280]],![none,none,none,none],![16,149,151,156]⟩ (by rfl) fullC158
private def fullS156 : List Block := t156 :: fullS157
private theorem fullC156 : Certified parent full fullS156 :=
  certCons (a := t156) (xs := fullS157)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[297,256,57,0,566],[327,205,102,0,542]],![none,none,none,none],![46,154,157,161]⟩ (by rfl) fullC157
private def fullS155 : List Block := t155 :: fullS156
private theorem fullC155 : Certified parent full fullS155 :=
  certCons (a := t155) (xs := fullS156)
    ⟨![[976,823,393,0,1336],[559,1282,135,0,1552],[253,314,145,0,464],[327,205,102,0,542]],![none,none,none,none],![45,147,154,153]⟩ (by rfl) fullC156
private def fullS154 : List Block := t154 :: fullS155
private theorem fullC154 : Certified parent full fullS154 :=
  certCons (a := t154) (xs := fullS155)
    ⟨![[976,823,393,0,1336],[559,1282,135,0,1552],[327,205,102,0,542],[297,256,57,0,566]],![none,none,none,none],![21,156,161,155]⟩ (by rfl) fullC155
private def fullS153 : List Block := t153 :: fullS154
private theorem fullC153 : Certified parent full fullS153 :=
  certCons (a := t153) (xs := fullS154)
    ⟨![[976,823,393,0,1336],[559,1282,135,0,1552],[971,1031,480,0,1046],[253,314,145,0,464]],![none,none,none,none],![26,145,155,152]⟩ (by rfl) fullC154
private def fullS152 : List Block := t152 :: fullS153
private theorem fullC152 : Certified parent full fullS152 :=
  certCons (a := t152) (xs := fullS153)
    ⟨![[976,823,393,0,1336],[559,1282,135,0,1552],[267,440,75,0,394],[971,1031,480,0,1046]],![none,none,none,none],![17,150,153,160]⟩ (by rfl) fullC153
private def fullS151 : List Block := t151 :: fullS152
private theorem fullC151 : Certified parent full fullS151 :=
  certCons (a := t151) (xs := fullS152)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[1193,704,351,0,1280],[971,1031,480,0,1046]],![none,none,none,none],![59,143,150,157]⟩ (by rfl) fullC152
private def fullS150 : List Block := t150 :: fullS151
private theorem fullC150 : Certified parent full fullS150 :=
  certCons (a := t150) (xs := fullS151)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[971,1031,480,0,1046],[267,440,75,0,394]],![none,none,none,none],![93,152,160,151]⟩ (by rfl) fullC151
private def fullS149 : List Block := t149 :: fullS150
private theorem fullC149 : Certified parent full fullS149 :=
  certCons (a := t149) (xs := fullS150)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[1193,704,351,0,1280],[327,205,102,0,542]],![none,none,none,none],![13,157,148,143]⟩ (by rfl) fullC150
private def fullS148 : List Block := t148 :: fullS149
private theorem fullC148 : Certified parent full fullS148 :=
  certCons (a := t148) (xs := fullS149)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[327,205,102,0,542],[51,22,21,0,74]],![none,none,none,none],![31,146,159,149]⟩ (by rfl) fullC149
private def fullS147 : List Block := t147 :: fullS148
private theorem fullC147 : Certified parent full fullS147 :=
  certCons (a := t147) (xs := fullS148)
    ⟨![[976,823,393,0,1336],[137,86,105,0,176],[327,205,102,0,542],[253,314,145,0,464]],![none,none,none,none],![63,155,145,146]⟩ (by rfl) fullC148
private def fullS146 : List Block := t146 :: fullS147
private theorem fullC146 : Certified parent full fullS146 :=
  certCons (a := t146) (xs := fullS147)
    ⟨![[976,823,393,0,1336],[137,86,105,0,176],[51,22,21,0,74],[327,205,102,0,542]],![none,none,none,none],![6,148,147,159]⟩ (by rfl) fullC147
private def fullS145 : List Block := t145 :: fullS146
private theorem fullC145 : Certified parent full fullS145 :=
  certCons (a := t145) (xs := fullS146)
    ⟨![[976,823,393,0,1336],[137,86,105,0,176],[253,314,145,0,464],[971,1031,480,0,1046]],![none,none,none,none],![69,153,144,147]⟩ (by rfl) fullC146
private def fullS144 : List Block := t144 :: fullS145
private theorem fullC144 : Certified parent full fullS144 :=
  certCons (a := t144) (xs := fullS145)
    ⟨![[976,823,393,0,1336],[137,86,105,0,176],[971,1031,480,0,1046],[163,106,105,0,130]],![none,none,none,none],![90,142,158,145]⟩ (by rfl) fullC145
private def fullS143 : List Block := t143 :: fullS144
private theorem fullC143 : Certified parent full fullS143 :=
  certCons (a := t143) (xs := fullS144)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[971,1031,480,0,1046],[1193,704,351,0,1280]],![none,none,none,none],![30,151,149,142]⟩ (by rfl) fullC144
private def fullS142 : List Block := t142 :: fullS143
private theorem fullC142 : Certified parent full fullS142 :=
  certCons (a := t142) (xs := fullS143)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[163,106,105,0,130],[971,1031,480,0,1046]],![none,none,none,none],![54,144,143,158]⟩ (by rfl) fullC143
private def fullS141 : List Block := t141 :: fullS142
private theorem fullC141 : Certified parent full fullS141 :=
  certCons (a := t141) (xs := fullS142)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[137,86,105,0,176],[51,22,21,0,74]],![none,none,none,none],![159,134,136,140]⟩ (by rfl) fullC142
private def fullS140 : List Block := t140 :: fullS141
private theorem fullC140 : Certified parent full fullS140 :=
  certCons (a := t140) (xs := fullS141)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[163,106,105,0,130],[137,86,105,0,176]],![none,none,none,none],![158,132,141,130]⟩ (by rfl) fullC141
private def fullS139 : List Block := t139 :: fullS140
private theorem fullC139 : Certified parent full fullS139 :=
  certCons (a := t139) (xs := fullS140)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[11,0,9,0,4],[9,2,9,0,4]],![none,none,none,none],![121,126,138,128]⟩ (by rfl) fullC140
private def fullS138 : List Block := t138 :: fullS139
private theorem fullC138 : Certified parent full fullS138 :=
  certCons (a := t138) (xs := fullS139)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[9,2,9,0,4],[9,4,7,0,4]],![none,none,none,none],![120,124,122,139]⟩ (by rfl) fullC139
private def fullS137 : List Block := t137 :: fullS138
private theorem fullC137 : Certified parent full fullS137 :=
  certCons (a := t137) (xs := fullS138)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[64,11,42,0,51],[205,64,105,0,130]],![none,none,none,none],![15,129,131,136]⟩ (by rfl) fullC138
private def fullS136 : List Block := t136 :: fullS137
private theorem fullC136 : Certified parent full fullS136 :=
  certCons (a := t136) (xs := fullS137)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[51,22,21,0,74],[64,11,42,0,51]],![none,none,none,none],![56,134,137,141]⟩ (by rfl) fullC137
private def fullS135 : List Block := t135 :: fullS136
private theorem fullC135 : Certified parent full fullS135 :=
  certCons (a := t135) (xs := fullS136)
    ⟨![[92,32,63,0,65],[137,86,105,0,176],[163,64,147,0,130],[64,11,42,0,51]],![none,none,none,none],![38,127,134,133]⟩ (by rfl) fullC136
private def fullS134 : List Block := t134 :: fullS135
private theorem fullC134 : Certified parent full fullS134 :=
  certCons (a := t134) (xs := fullS135)
    ⟨![[92,32,63,0,65],[137,86,105,0,176],[64,11,42,0,51],[51,22,21,0,74]],![none,none,none,none],![4,136,141,135]⟩ (by rfl) fullC135
private def fullS133 : List Block := t133 :: fullS134
private theorem fullC133 : Certified parent full fullS133 :=
  certCons (a := t133) (xs := fullS134)
    ⟨![[92,32,63,0,65],[137,86,105,0,176],[176,95,126,0,107],[163,64,147,0,130]],![none,none,none,none],![87,125,135,132]⟩ (by rfl) fullC134
private def fullS132 : List Block := t132 :: fullS133
private theorem fullC132 : Certified parent full fullS132 :=
  certCons (a := t132) (xs := fullS133)
    ⟨![[92,32,63,0,65],[137,86,105,0,176],[163,106,105,0,130],[176,95,126,0,107]],![none,none,none,none],![89,130,133,140]⟩ (by rfl) fullC133
private def fullS131 : List Block := t131 :: fullS132
private theorem fullC131 : Certified parent full fullS131 :=
  certCons (a := t131) (xs := fullS132)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[205,64,105,0,130],[176,95,126,0,107]],![none,none,none,none],![96,123,130,137]⟩ (by rfl) fullC132
private def fullS130 : List Block := t130 :: fullS131
private theorem fullC130 : Certified parent full fullS130 :=
  certCons (a := t130) (xs := fullS131)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[176,95,126,0,107],[163,106,105,0,130]],![none,none,none,none],![33,132,140,131]⟩ (by rfl) fullC131
private def fullS129 : List Block := t129 :: fullS130
private theorem fullC129 : Certified parent full fullS129 :=
  certCons (a := t129) (xs := fullS130)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[205,64,105,0,130],[64,11,42,0,51]],![none,none,none,none],![23,137,128,123]⟩ (by rfl) fullC130
private def fullS128 : List Block := t128 :: fullS129
private theorem fullC128 : Certified parent full fullS128 :=
  certCons (a := t128) (xs := fullS129)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[64,11,42,0,51],[11,0,9,0,4]],![none,none,none,none],![0,126,139,129]⟩ (by rfl) fullC129
private def fullS127 : List Block := t127 :: fullS128
private theorem fullC127 : Certified parent full fullS127 :=
  certCons (a := t127) (xs := fullS128)
    ⟨![[92,32,63,0,65],[9,2,9,0,4],[64,11,42,0,51],[163,64,147,0,130]],![none,none,none,none],![57,135,125,126]⟩ (by rfl) fullC128
private def fullS126 : List Block := t126 :: fullS127
private theorem fullC126 : Certified parent full fullS126 :=
  certCons (a := t126) (xs := fullS127)
    ⟨![[92,32,63,0,65],[9,2,9,0,4],[11,0,9,0,4],[64,11,42,0,51]],![none,none,none,none],![62,128,127,139]⟩ (by rfl) fullC127
private def fullS125 : List Block := t125 :: fullS126
private theorem fullC125 : Certified parent full fullS125 :=
  certCons (a := t125) (xs := fullS126)
    ⟨![[92,32,63,0,65],[9,2,9,0,4],[163,64,147,0,130],[176,95,126,0,107]],![none,none,none,none],![82,133,124,127]⟩ (by rfl) fullC126
private def fullS124 : List Block := t124 :: fullS125
private theorem fullC124 : Certified parent full fullS124 :=
  certCons (a := t124) (xs := fullS125)
    ⟨![[92,32,63,0,65],[9,2,9,0,4],[176,95,126,0,107],[9,4,7,0,4]],![none,none,none,none],![68,122,138,125]⟩ (by rfl) fullC125
private def fullS123 : List Block := t123 :: fullS124
private theorem fullC123 : Certified parent full fullS123 :=
  certCons (a := t123) (xs := fullS124)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[176,95,126,0,107],[205,64,105,0,130]],![none,none,none,none],![41,131,129,122]⟩ (by rfl) fullC124
private def fullS122 : List Block := t122 :: fullS123
private theorem fullC122 : Certified parent full fullS122 :=
  certCons (a := t122) (xs := fullS123)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[9,4,7,0,4],[176,95,126,0,107]],![none,none,none,none],![81,124,123,138]⟩ (by rfl) fullC123
private def fullS121 : List Block := t121 :: fullS122
private theorem fullC121 : Certified parent full fullS121 :=
  certCons (a := t121) (xs := fullS122)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[9,2,9,0,4],[11,0,9,0,4]],![none,none,none,none],![139,114,116,120]⟩ (by rfl) fullC122
private def fullS120 : List Block := t120 :: fullS121
private theorem fullC120 : Certified parent full fullS120 :=
  certCons (a := t120) (xs := fullS121)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[9,4,7,0,4],[9,2,9,0,4]],![none,none,none,none],![138,112,121,110]⟩ (by rfl) fullC121
private def fullS119 : List Block := t119 :: fullS120
private theorem fullC119 : Certified parent full fullS119 :=
  certCons (a := t119) (xs := fullS120)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[0,0,0,1,0],[0,0,1,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,106,118,108]⟩ (by rfl) fullC120
private def fullS118 : List Block := t118 :: fullS119
private theorem fullC118 : Certified parent full fullS118 :=
  certCons (a := t118) (xs := fullS119)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,104,102,119]⟩ (by rfl) fullC119
private def fullS117 : List Block := t117 :: fullS118
private theorem fullC117 : Certified parent full fullS117 :=
  certCons (a := t117) (xs := fullS118)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[2,9,0,11,4],[13,2,7,0,4]],![none,none,none,none],![24,109,111,116]⟩ (by rfl) fullC118
private def fullS116 : List Block := t116 :: fullS117
private theorem fullC116 : Certified parent full fullS116 :=
  certCons (a := t116) (xs := fullS117)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[11,0,9,0,4],[2,9,0,11,4]],![none,none,none,none],![0,114,117,121]⟩ (by rfl) fullC117
private def fullS115 : List Block := t115 :: fullS116
private theorem fullC115 : Certified parent full fullS115 :=
  certCons (a := t115) (xs := fullS116)
    ⟨![[11,1,10,0,2],[9,2,9,0,4],[9,2,11,0,4],[2,9,0,11,4]],![none,none,none,none],![51,107,114,113]⟩ (by rfl) fullC116
private def fullS114 : List Block := t114 :: fullS115
private theorem fullC114 : Certified parent full fullS114 :=
  certCons (a := t114) (xs := fullS115)
    ⟨![[11,1,10,0,2],[9,2,9,0,4],[2,9,0,11,4],[11,0,9,0,4]],![none,none,none,none],![62,116,121,115]⟩ (by rfl) fullC115
private def fullS113 : List Block := t113 :: fullS114
private theorem fullC113 : Certified parent full fullS113 :=
  certCons (a := t113) (xs := fullS114)
    ⟨![[11,1,10,0,2],[9,2,9,0,4],[9,6,7,0,4],[9,2,11,0,4]],![none,none,none,none],![86,105,115,112]⟩ (by rfl) fullC114
private def fullS112 : List Block := t112 :: fullS113
private theorem fullC112 : Certified parent full fullS112 :=
  certCons (a := t112) (xs := fullS113)
    ⟨![[11,1,10,0,2],[9,2,9,0,4],[9,4,7,0,4],[9,6,7,0,4]],![none,none,none,none],![68,110,113,120]⟩ (by rfl) fullC113
private def fullS111 : List Block := t111 :: fullS112
private theorem fullC111 : Certified parent full fullS111 :=
  certCons (a := t111) (xs := fullS112)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[13,2,7,0,4],[9,6,7,0,4]],![none,none,none,none],![80,103,110,117]⟩ (by rfl) fullC112
private def fullS110 : List Block := t110 :: fullS111
private theorem fullC110 : Certified parent full fullS110 :=
  certCons (a := t110) (xs := fullS111)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[9,6,7,0,4],[9,4,7,0,4]],![none,none,none,none],![81,112,120,111]⟩ (by rfl) fullC111
private def fullS109 : List Block := t109 :: fullS110
private theorem fullC109 : Certified parent full fullS109 :=
  certCons (a := t109) (xs := fullS110)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[13,2,7,0,4],[2,9,0,11,4]],![none,none,none,none],![29,117,108,103]⟩ (by rfl) fullC110
private def fullS108 : List Block := t108 :: fullS109
private theorem fullC108 : Certified parent full fullS108 :=
  certCons (a := t108) (xs := fullS109)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[2,9,0,11,4],[0,0,0,1,0]],![none,none,none,none],![35,106,119,109]⟩ (by rfl) fullC109
private def fullS107 : List Block := t107 :: fullS108
private theorem fullC107 : Certified parent full fullS107 :=
  certCons (a := t107) (xs := fullS108)
    ⟨![[11,1,10,0,2],[0,0,1,0,0],[2,9,0,11,4],[9,2,11,0,4]],![none,none,none,none],![65,115,105,106]⟩ (by rfl) fullC108
private def fullS106 : List Block := t106 :: fullS107
private theorem fullC106 : Certified parent full fullS106 :=
  certCons (a := t106) (xs := fullS107)
    ⟨![[11,1,10,0,2],[0,0,1,0,0],[0,0,0,1,0],[2,9,0,11,4]],![none,none,none,none],![44,108,107,119]⟩ (by rfl) fullC107
private def fullS105 : List Block := t105 :: fullS106
private theorem fullC105 : Certified parent full fullS105 :=
  certCons (a := t105) (xs := fullS106)
    ⟨![[11,1,10,0,2],[0,0,1,0,0],[9,2,11,0,4],[9,6,7,0,4]],![none,none,none,none],![73,113,104,107]⟩ (by rfl) fullC106
private def fullS104 : List Block := t104 :: fullS105
private theorem fullC104 : Certified parent full fullS104 :=
  certCons (a := t104) (xs := fullS105)
    ⟨![[11,1,10,0,2],[0,0,1,0,0],[9,6,7,0,4],[0,1,0,0,0]],![none,none,none,none],![49,102,118,105]⟩ (by rfl) fullC105
private def fullS103 : List Block := t103 :: fullS104
private theorem fullC103 : Certified parent full fullS103 :=
  certCons (a := t103) (xs := fullS104)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[9,6,7,0,4],[13,2,7,0,4]],![none,none,none,none],![1,111,109,102]⟩ (by rfl) fullC104
private def fullS102 : List Block := t102 :: fullS103
private theorem fullC102 : Certified parent full fullS102 :=
  certCons (a := t102) (xs := fullS103)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[0,1,0,0,0],[9,6,7,0,4]],![none,none,none,none],![66,104,103,118]⟩ (by rfl) fullC103
private def fullS101 : List Block := t101 :: fullS102
private theorem fullC101 : Certified parent full fullS101 :=
  certCons (a := t101) (xs := fullS102)
    ⟨![[4,7,0,0,7],[0,0,0,0,1],[0,1,0,0,0],[1343,2654,135,0,2924]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![100,99,25,0]⟩ (by rfl) fullC102
private def fullS100 : List Block := t100 :: fullS101
private theorem fullC100 : Certified parent full fullS100 :=
  certCons (a := t100) (xs := fullS101)
    ⟨![[1343,2654,135,0,2924],[0,0,0,0,1],[0,1,0,0,0],[559,1282,135,0,1552]],![none,none,none,none],![3,50,75,101]⟩ (by rfl) fullC101
private def fullS99 : List Block := t99 :: fullS100
private theorem fullC99 : Certified parent full fullS99 :=
  certCons (a := t99) (xs := fullS100)
    ⟨![[0,1,0,0,0],[1343,2654,135,0,2924],[659,930,75,0,688],[4,7,0,0,7]],![none,none,none,none],![173,58,101,50]⟩ (by rfl) fullC100
private def fullS98 : List Block := t98 :: fullS99
private theorem fullC98 : Certified parent full fullS98 :=
  certCons (a := t98) (xs := fullS99)
    ⟨![[2701,1786,261,0,2308],[13,2,7,0,4],[659,930,75,0,688],[8,5,0,0,5]],![none,none,none,none],![85,171,12,78]⟩ (by rfl) fullC99
private def fullS97 : List Block := t97 :: fullS98
private theorem fullC97 : Certified parent full fullS97 :=
  certCons (a := t97) (xs := fullS98)
    ⟨![[9,6,7,0,4],[2701,1786,261,0,2308],[971,1031,480,0,1046],[205,64,105,0,130]],![none,none,none,none],![60,84,92,95]⟩ (by rfl) fullC98
private def fullS96 : List Block := t96 :: fullS97
private theorem fullC96 : Certified parent full fullS96 :=
  certCons (a := t96) (xs := fullS97)
    ⟨![[179,86,63,0,176],[9,6,7,0,4],[205,64,105,0,130],[176,95,126,0,107]],![none,none,none,none],![79,131,33,84]⟩ (by rfl) fullC97
private def fullS95 : List Block := t95 :: fullS96
private theorem fullC95 : Certified parent full fullS95 :=
  certCons (a := t95) (xs := fullS96)
    ⟨![[2701,1786,261,0,2308],[9,6,7,0,4],[971,1031,480,0,1046],[659,930,75,0,688]],![none,none,none,none],![74,94,78,97]⟩ (by rfl) fullC96
private def fullS94 : List Block := t94 :: fullS95
private theorem fullC94 : Certified parent full fullS94 :=
  certCons (a := t94) (xs := fullS95)
    ⟨![[2701,1786,261,0,2308],[1133,806,261,0,1328],[659,930,75,0,688],[971,1031,480,0,1046]],![none,none,none,none],![93,95,59,163]⟩ (by rfl) fullC95
private def fullS93 : List Block := t93 :: fullS94
private theorem fullC93 : Certified parent full fullS93 :=
  certCons (a := t93) (xs := fullS94)
    ⟨![[267,440,75,0,394],[971,1031,480,0,1046],[659,930,75,0,688],[1133,806,261,0,1328]],![none,none,none,none],![94,162,150,74]⟩ (by rfl) fullC94
private def fullS92 : List Block := t92 :: fullS93
private theorem fullC92 : Certified parent full fullS92 :=
  certCons (a := t92) (xs := fullS93)
    ⟨![[9,6,7,0,4],[2701,1786,261,0,2308],[205,64,105,0,130],[13,2,7,0,4]],![none,none,none,none],![20,79,78,97]⟩ (by rfl) fullC93
private def fullS91 : List Block := t91 :: fullS92
private theorem fullC91 : Certified parent full fullS91 :=
  certCons (a := t91) (xs := fullS92)
    ⟨![[659,930,75,0,688],[559,1282,135,0,1552],[0,1,0,0,0],[267,440,75,0,394]],![none,none,none,none],![76,32,164,50]⟩ (by rfl) fullC92
private def fullS90 : List Block := t90 :: fullS91
private theorem fullC90 : Certified parent full fullS90 :=
  certCons (a := t90) (xs := fullS91)
    ⟨![[137,86,105,0,176],[971,1031,480,0,1046],[163,106,105,0,130],[9,6,7,0,4]],![none,none,none,none],![54,89,69,144]⟩ (by rfl) fullC91
private def fullS89 : List Block := t89 :: fullS90
private theorem fullC89 : Certified parent full fullS89 :=
  certCons (a := t89) (xs := fullS90)
    ⟨![[176,95,126,0,107],[163,106,105,0,130],[9,6,7,0,4],[137,86,105,0,176]],![none,none,none,none],![90,87,132,33]⟩ (by rfl) fullC90
private def fullS88 : List Block := t88 :: fullS89
private theorem fullC88 : Certified parent full fullS88 :=
  certCons (a := t88) (xs := fullS89)
    ⟨![[253,314,145,0,464],[163,64,147,0,130],[9,6,7,0,4],[137,86,105,0,176]],![none,none,none,none],![87,69,53,83]⟩ (by rfl) fullC89
private def fullS87 : List Block := t87 :: fullS88
private theorem fullC87 : Certified parent full fullS87 :=
  certCons (a := t87) (xs := fullS88)
    ⟨![[176,95,126,0,107],[137,86,105,0,176],[9,6,7,0,4],[163,64,147,0,130]],![none,none,none,none],![88,82,133,89]⟩ (by rfl) fullC88
private def fullS86 : List Block := t86 :: fullS87
private theorem fullC86 : Certified parent full fullS86 :=
  certCons (a := t86) (xs := fullS87)
    ⟨![[9,2,11,0,4],[9,2,9,0,4],[9,6,7,0,4],[163,64,147,0,130]],![none,none,none,none],![82,83,51,113]⟩ (by rfl) fullC87
private def fullS85 : List Block := t85 :: fullS86
private theorem fullC85 : Certified parent full fullS85 :=
  certCons (a := t85) (xs := fullS86)
    ⟨![[4,5,0,0,3],[659,930,75,0,688],[13,2,7,0,4],[8,5,0,0,5]],![none,none,none,none],![98,2,170,28]⟩ (by rfl) fullC86
private def fullS84 : List Block := t84 :: fullS85
private theorem fullC84 : Certified parent full fullS84 :=
  certCons (a := t84) (xs := fullS85)
    ⟨![[179,86,63,0,176],[9,6,7,0,4],[971,1031,480,0,1046],[205,64,105,0,130]],![none,none,none,none],![97,30,96,54]⟩ (by rfl) fullC85
private def fullS83 : List Block := t83 :: fullS84
private theorem fullC83 : Certified parent full fullS83 :=
  certCons (a := t83) (xs := fullS84)
    ⟨![[9,2,11,0,4],[163,64,147,0,130],[9,6,7,0,4],[253,314,145,0,464]],![none,none,none,none],![88,67,53,86]⟩ (by rfl) fullC84
private def fullS82 : List Block := t82 :: fullS83
private theorem fullC82 : Certified parent full fullS82 :=
  certCons (a := t82) (xs := fullS83)
    ⟨![[9,2,9,0,4],[176,95,126,0,107],[9,6,7,0,4],[163,64,147,0,130]],![none,none,none,none],![87,86,125,68]⟩ (by rfl) fullC83
private def fullS81 : List Block := t81 :: fullS82
private theorem fullC81 : Certified parent full fullS81 :=
  certCons (a := t81) (xs := fullS82)
    ⟨![[9,4,7,0,4],[11,2,7,0,4],[9,6,7,0,4],[176,95,126,0,107]],![none,none,none,none],![80,68,122,110]⟩ (by rfl) fullC82
private def fullS80 : List Block := t80 :: fullS81
private theorem fullC80 : Certified parent full fullS80 :=
  certCons (a := t80) (xs := fullS81)
    ⟨![[176,95,126,0,107],[11,2,7,0,4],[9,6,7,0,4],[13,2,7,0,4]],![none,none,none,none],![111,79,41,81]⟩ (by rfl) fullC81
private def fullS79 : List Block := t79 :: fullS80
private theorem fullC79 : Certified parent full fullS79 :=
  certCons (a := t79) (xs := fullS80)
    ⟨![[176,95,126,0,107],[13,2,7,0,4],[9,6,7,0,4],[205,64,105,0,130]],![none,none,none,none],![92,96,41,80]⟩ (by rfl) fullC80
private def fullS78 : List Block := t78 :: fullS79
private theorem fullC78 : Certified parent full fullS78 :=
  certCons (a := t78) (xs := fullS79)
    ⟨![[9,6,7,0,4],[2701,1786,261,0,2308],[13,2,7,0,4],[659,930,75,0,688]],![none,none,none,none],![98,28,95,92]⟩ (by rfl) fullC79
private def fullS77 : List Block := t77 :: fullS78
private theorem fullC77 : Certified parent full fullS77 :=
  certCons (a := t77) (xs := fullS78)
    ⟨![[4,3,0,0,5],[179,86,63,0,176],[689,550,57,0,1056],[8,5,0,0,5]],![none,none,none,none],![8,176,19,52]⟩ (by rfl) fullC78
private def fullS76 : List Block := t76 :: fullS77
private theorem fullC76 : Certified parent full fullS76 :=
  certCons (a := t76) (xs := fullS77)
    ⟨![[267,440,75,0,394],[559,1282,135,0,1552],[0,1,0,0,0],[9,6,7,0,4]],![none,none,none,none],![49,32,17,91]⟩ (by rfl) fullC77
private def fullS75 : List Block := t75 :: fullS76
private theorem fullC75 : Certified parent full fullS75 :=
  certCons (a := t75) (xs := fullS76)
    ⟨![[689,550,57,0,1056],[559,1282,135,0,1552],[0,0,0,0,1],[1343,2654,135,0,2924]],![none,none,none,none],![100,25,167,61]⟩ (by rfl) fullC76
private def fullS74 : List Block := t74 :: fullS75
private theorem fullC74 : Certified parent full fullS74 :=
  certCons (a := t74) (xs := fullS75)
    ⟨![[9,6,7,0,4],[971,1031,480,0,1046],[659,930,75,0,688],[267,440,75,0,394]],![none,none,none,none],![93,32,17,95]⟩ (by rfl) fullC75
private def fullS73 : List Block := t73 :: fullS74
private theorem fullC73 : Certified parent full fullS73 :=
  certCons (a := t73) (xs := fullS74)
    ⟨![[9,6,7,0,4],[559,1282,135,0,1552],[0,0,1,0,0],[9,2,11,0,4]],![none,none,none,none],![72,105,67,49]⟩ (by rfl) fullC74
private def fullS72 : List Block := t72 :: fullS73
private theorem fullC72 : Certified parent full fullS72 :=
  certCons (a := t72) (xs := fullS73)
    ⟨![[253,314,145,0,464],[559,1282,135,0,1552],[9,2,11,0,4],[0,0,1,0,0]],![none,none,none,none],![73,70,48,67]⟩ (by rfl) fullC73
private def fullS71 : List Block := t71 :: fullS72
private theorem fullC71 : Certified parent full fullS71 :=
  certCons (a := t71) (xs := fullS72)
    ⟨![[4,5,0,0,3],[659,930,75,0,688],[0,1,0,0,0],[9,6,7,0,4]],![none,none,none,none],![32,66,28,58]⟩ (by rfl) fullC72
private def fullS70 : List Block := t70 :: fullS71
private theorem fullC70 : Certified parent full fullS70 :=
  certCons (a := t70) (xs := fullS71)
    ⟨![[253,314,145,0,464],[0,0,1,0,0],[9,2,11,0,4],[0,0,0,0,1]],![none,none,none,none],![65,5,48,72]⟩ (by rfl) fullC71
private def fullS69 : List Block := t69 :: fullS70
private theorem fullC69 : Certified parent full fullS69 :=
  certCons (a := t69) (xs := fullS70)
    ⟨![[137,86,105,0,176],[971,1031,480,0,1046],[9,6,7,0,4],[253,314,145,0,464]],![none,none,none,none],![26,88,145,90]⟩ (by rfl) fullC70
private def fullS68 : List Block := t68 :: fullS69
private theorem fullC68 : Certified parent full fullS68 :=
  certCons (a := t68) (xs := fullS69)
    ⟨![[9,2,9,0,4],[176,95,126,0,107],[9,4,7,0,4],[9,6,7,0,4]],![none,none,none,none],![81,112,82,124]⟩ (by rfl) fullC69
private def fullS67 : List Block := t67 :: fullS68
private theorem fullC67 : Certified parent full fullS67 :=
  certCons (a := t67) (xs := fullS68)
    ⟨![[253,314,145,0,464],[559,1282,135,0,1552],[9,6,7,0,4],[9,2,11,0,4]],![none,none,none,none],![73,83,72,26]⟩ (by rfl) fullC68
private def fullS66 : List Block := t66 :: fullS67
private theorem fullC66 : Certified parent full fullS66 :=
  certCons (a := t66) (xs := fullS67)
    ⟨![[9,6,7,0,4],[1,0,0,0,0],[0,1,0,0,0],[4,5,0,0,3]],![some ⟨⟨0,1,-1⟩,-45864⟩,none,none,none],![0,71,1,102]⟩ (by rfl) fullC67
private def fullS65 : List Block := t65 :: fullS66
private theorem fullC65 : Certified parent full fullS65 :=
  certCons (a := t65) (xs := fullS66)
    ⟨![[0,0,1,0,0],[2,9,0,11,4],[9,2,11,0,4],[0,0,0,0,1]],![none,none,none,none],![64,70,44,107]⟩ (by rfl) fullC66
private def fullS64 : List Block := t64 :: fullS65
private theorem fullC64 : Certified parent full fullS64 :=
  certCons (a := t64) (xs := fullS65)
    ⟨![[2,9,0,11,4],[64,11,42,0,51],[9,2,11,0,4],[0,0,0,0,1]],![none,none,none,none],![18,65,37,55]⟩ (by rfl) fullC65
private def fullS63 : List Block := t63 :: fullS64
private theorem fullC63 : Certified parent full fullS63 :=
  certCons (a := t63) (xs := fullS64)
    ⟨![[137,86,105,0,176],[327,205,102,0,542],[253,314,145,0,464],[0,0,0,0,1]],![none,none,none,none],![45,5,6,147]⟩ (by rfl) fullC64
private def fullS62 : List Block := t62 :: fullS63
private theorem fullC62 : Certified parent full fullS62 :=
  certCons (a := t62) (xs := fullS63)
    ⟨![[9,2,9,0,4],[64,11,42,0,51],[2,9,0,11,4],[11,0,9,0,4]],![none,none,none,none],![0,114,126,57]⟩ (by rfl) fullC63
private def fullS61 : List Block := t61 :: fullS62
private theorem fullC61 : Certified parent full fullS61 :=
  certCons (a := t61) (xs := fullS62)
    ⟨![[689,550,57,0,1056],[559,1282,135,0,1552],[297,256,57,0,566],[0,0,0,0,1]],![none,none,none,none],![21,27,75,166]⟩ (by rfl) fullC62
private def fullS60 : List Block := t60 :: fullS61
private theorem fullC60 : Certified parent full fullS60 :=
  certCons (a := t60) (xs := fullS61)
    ⟨![[1193,704,351,0,1280],[205,64,105,0,130],[971,1031,480,0,1046],[2701,1786,261,0,2308]],![none,none,none,none],![97,59,47,30]⟩ (by rfl) fullC61
private def fullS59 : List Block := t59 :: fullS60
private theorem fullC59 : Certified parent full fullS59 :=
  certCons (a := t59) (xs := fullS60)
    ⟨![[1193,704,351,0,1280],[2701,1786,261,0,2308],[971,1031,480,0,1046],[1133,806,261,0,1328]],![none,none,none,none],![94,151,34,60]⟩ (by rfl) fullC60
private def fullS58 : List Block := t58 :: fullS59
private theorem fullC58 : Certified parent full fullS58 :=
  certCons (a := t58) (xs := fullS59)
    ⟨![[4,5,0,0,3],[4,7,0,0,7],[0,1,0,0,0],[659,930,75,0,688]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![99,71,172,0]⟩ (by rfl) fullC59
private def fullS57 : List Block := t57 :: fullS58
private theorem fullC57 : Certified parent full fullS57 :=
  certCons (a := t57) (xs := fullS58)
    ⟨![[64,11,42,0,51],[9,2,9,0,4],[2,9,0,11,4],[163,64,147,0,130]],![none,none,none,none],![51,55,127,62]⟩ (by rfl) fullC58
private def fullS56 : List Block := t56 :: fullS57
private theorem fullC56 : Certified parent full fullS56 :=
  certCons (a := t56) (xs := fullS57)
    ⟨![[179,86,63,0,176],[64,11,42,0,51],[13,2,7,0,4],[51,22,21,0,74]],![none,none,none,none],![10,11,136,15]⟩ (by rfl) fullC57
private def fullS55 : List Block := t55 :: fullS56
private theorem fullC55 : Certified parent full fullS55 :=
  certCons (a := t55) (xs := fullS56)
    ⟨![[163,64,147,0,130],[64,11,42,0,51],[9,2,11,0,4],[2,9,0,11,4]],![none,none,none,none],![64,51,57,18]⟩ (by rfl) fullC56
private def fullS54 : List Block := t54 :: fullS55
private theorem fullC54 : Certified parent full fullS54 :=
  certCons (a := t54) (xs := fullS55)
    ⟨![[9,6,7,0,4],[163,106,105,0,130],[179,86,63,0,176],[971,1031,480,0,1046]],![none,none,none,none],![142,84,90,33]⟩ (by rfl) fullC55
private def fullS53 : List Block := t53 :: fullS54
private theorem fullC53 : Certified parent full fullS53 :=
  certCons (a := t53) (xs := fullS54)
    ⟨![[253,314,145,0,464],[137,86,105,0,176],[9,2,11,0,4],[163,64,147,0,130]],![none,none,none,none],![7,83,88,5]⟩ (by rfl) fullC54
private def fullS52 : List Block := t52 :: fullS53
private theorem fullC52 : Certified parent full fullS52 :=
  certCons (a := t52) (xs := fullS53)
    ⟨![[4,3,0,0,5],[179,86,63,0,176],[51,22,21,0,74],[689,550,57,0,1056]],![none,none,none,none],![31,43,77,11]⟩ (by rfl) fullC53
private def fullS51 : List Block := t51 :: fullS52
private theorem fullC51 : Certified parent full fullS51 :=
  certCons (a := t51) (xs := fullS52)
    ⟨![[163,64,147,0,130],[2,9,0,11,4],[9,2,11,0,4],[9,2,9,0,4]],![none,none,none,none],![115,86,57,55]⟩ (by rfl) fullC52
private def fullS50 : List Block := t50 :: fullS51
private theorem fullC50 : Certified parent full fullS50 :=
  certCons (a := t50) (xs := fullS51)
    ⟨![[559,1282,135,0,1552],[659,930,75,0,688],[0,1,0,0,0],[1343,2654,135,0,2924]],![none,none,none,none],![99,100,165,91]⟩ (by rfl) fullC51
private def fullS49 : List Block := t49 :: fullS50
private theorem fullC49 : Certified parent full fullS49 :=
  certCons (a := t49) (xs := fullS50)
    ⟨![[559,1282,135,0,1552],[9,6,7,0,4],[0,0,1,0,0],[0,1,0,0,0]],![none,none,none,none],![104,3,76,73]⟩ (by rfl) fullC50
private def fullS48 : List Block := t48 :: fullS49
private theorem fullC48 : Certified parent full fullS48 :=
  certCons (a := t48) (xs := fullS49)
    ⟨![[559,1282,135,0,1552],[0,0,1,0,0],[253,314,145,0,464],[0,0,0,0,1]],![none,none,none,none],![70,45,3,72]⟩ (by rfl) fullC49
private def fullS47 : List Block := t47 :: fullS48
private theorem fullC47 : Certified parent full fullS47 :=
  certCons (a := t47) (xs := fullS48)
    ⟨![[179,86,63,0,176],[2701,1786,261,0,2308],[205,64,105,0,130],[1193,704,351,0,1280]],![none,none,none,none],![60,30,14,20]⟩ (by rfl) fullC48
private def fullS46 : List Block := t46 :: fullS47
private theorem fullC46 : Certified parent full fullS46 :=
  certCons (a := t46) (xs := fullS47)
    ⟨![[327,205,102,0,542],[1133,806,261,0,1328],[297,256,57,0,566],[689,550,57,0,1056]],![none,none,none,none],![168,27,16,156]⟩ (by rfl) fullC47
private def fullS45 : List Block := t45 :: fullS46
private theorem fullC45 : Certified parent full fullS45 :=
  certCons (a := t45) (xs := fullS46)
    ⟨![[559,1282,135,0,1552],[327,205,102,0,542],[0,0,0,0,1],[253,314,145,0,464]],![none,none,none,none],![63,48,155,21]⟩ (by rfl) fullC46
private def fullS44 : List Block := t44 :: fullS45
private theorem fullC44 : Certified parent full fullS44 :=
  certCons (a := t44) (xs := fullS45)
    ⟨![[0,0,0,1,0],[2,9,0,11,4],[0,0,1,0,0],[0,0,0,0,1]],![none,some ⟨⟨0,-1,-1⟩,-45864⟩,none,none],![65,0,35,106]⟩ (by rfl) fullC45
private def fullS43 : List Block := t43 :: fullS44
private theorem fullC43 : Certified parent full fullS43 :=
  certCons (a := t43) (xs := fullS44)
    ⟨![[51,22,21,0,74],[689,550,57,0,1056],[0,0,0,0,1],[4,3,0,0,5]],![none,none,none,none],![40,42,52,39]⟩ (by rfl) fullC44
private def fullS42 : List Block := t42 :: fullS43
private theorem fullC42 : Certified parent full fullS42 :=
  certCons (a := t42) (xs := fullS43)
    ⟨![[4,3,0,0,5],[1,0,0,0,0],[0,0,0,0,1],[51,22,21,0,74]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![36,43,22,0]⟩ (by rfl) fullC43
private def fullS41 : List Block := t41 :: fullS42
private theorem fullC41 : Certified parent full fullS41 :=
  certCons (a := t41) (xs := fullS42)
    ⟨![[11,2,7,0,4],[13,2,7,0,4],[176,95,126,0,107],[205,64,105,0,130]],![none,none,none,none],![79,123,23,80]⟩ (by rfl) fullC42
private def fullS40 : List Block := t40 :: fullS41
private theorem fullC40 : Certified parent full fullS40 :=
  certCons (a := t40) (xs := fullS41)
    ⟨![[0,0,0,0,1],[689,550,57,0,1056],[4,7,0,0,7],[4,3,0,0,5]],![none,some ⟨⟨0,1,-1⟩,-45864⟩,none,none],![174,0,43,25]⟩ (by rfl) fullC41
private def fullS39 : List Block := t39 :: fullS40
private theorem fullC39 : Certified parent full fullS39 :=
  certCons (a := t39) (xs := fullS40)
    ⟨![[327,205,102,0,542],[689,550,57,0,1056],[0,0,0,0,1],[51,22,21,0,74]],![none,none,none,none],![43,6,31,27]⟩ (by rfl) fullC40
private def fullS38 : List Block := t38 :: fullS39
private theorem fullC38 : Certified parent full fullS38 :=
  certCons (a := t38) (xs := fullS39)
    ⟨![[137,86,105,0,176],[0,0,0,0,1],[163,64,147,0,130],[64,11,42,0,51]],![none,none,none,none],![18,135,4,7]⟩ (by rfl) fullC39
private def fullS37 : List Block := t37 :: fullS38
private theorem fullC37 : Certified parent full fullS37 :=
  certCons (a := t37) (xs := fullS38)
    ⟨![[64,11,42,0,51],[51,22,21,0,74],[0,0,0,0,1],[2,9,0,11,4]],![none,none,none,none],![36,64,10,4]⟩ (by rfl) fullC38
private def fullS36 : List Block := t36 :: fullS37
private theorem fullC36 : Certified parent full fullS36 :=
  certCons (a := t36) (xs := fullS37)
    ⟨![[51,22,21,0,74],[1,0,0,0,0],[0,0,0,0,1],[2,9,0,11,4]],![none,none,none,none],![35,37,29,42]⟩ (by rfl) fullC37
private def fullS35 : List Block := t35 :: fullS36
private theorem fullC35 : Certified parent full fullS35 :=
  certCons (a := t35) (xs := fullS36)
    ⟨![[0,0,0,1,0],[2,9,0,11,4],[0,0,0,0,1],[1,0,0,0,0]],![none,some ⟨⟨1,0,-1⟩,-45864⟩,none,none],![36,0,108,44]⟩ (by rfl) fullC36
private def fullS34 : List Block := t34 :: fullS35
private theorem fullC34 : Certified parent full fullS34 :=
  certCons (a := t34) (xs := fullS35)
    ⟨![[2701,1786,261,0,2308],[689,550,57,0,1056],[1133,806,261,0,1328],[1193,704,351,0,1280]],![none,none,none,none],![16,59,14,169]⟩ (by rfl) fullC35
private def fullS33 : List Block := t33 :: fullS34
private theorem fullC33 : Certified parent full fullS33 :=
  certCons (a := t33) (xs := fullS34)
    ⟨![[163,106,105,0,130],[9,6,7,0,4],[179,86,63,0,176],[176,95,126,0,107]],![none,none,none,none],![96,130,89,54]⟩ (by rfl) fullC34
private def fullS32 : List Block := t32 :: fullS33
private theorem fullC32 : Certified parent full fullS32 :=
  certCons (a := t32) (xs := fullS33)
    ⟨![[659,930,75,0,688],[267,440,75,0,394],[0,1,0,0,0],[9,6,7,0,4]],![none,none,none,none],![76,71,74,91]⟩ (by rfl) fullC33
private def fullS31 : List Block := t31 :: fullS32
private theorem fullC31 : Certified parent full fullS31 :=
  certCons (a := t31) (xs := fullS32)
    ⟨![[327,205,102,0,542],[689,550,57,0,1056],[51,22,21,0,74],[179,86,63,0,176]],![none,none,none,none],![52,148,13,39]⟩ (by rfl) fullC32
private def fullS30 : List Block := t30 :: fullS31
private theorem fullC30 : Certified parent full fullS30 :=
  certCons (a := t30) (xs := fullS31)
    ⟨![[971,1031,480,0,1046],[179,86,63,0,176],[205,64,105,0,130],[1193,704,351,0,1280]],![none,none,none,none],![47,60,143,84]⟩ (by rfl) fullC31
private def fullS29 : List Block := t29 :: fullS30
private theorem fullC29 : Certified parent full fullS29 :=
  certCons (a := t29) (xs := fullS30)
    ⟨![[51,22,21,0,74],[1,0,0,0,0],[2,9,0,11,4],[13,2,7,0,4]],![none,none,none,none],![109,10,22,36]⟩ (by rfl) fullC30
private def fullS28 : List Block := t28 :: fullS29
private theorem fullC28 : Certified parent full fullS28 :=
  certCons (a := t28) (xs := fullS29)
    ⟨![[659,930,75,0,688],[4,5,0,0,3],[13,2,7,0,4],[9,6,7,0,4]],![none,none,none,none],![1,78,71,85]⟩ (by rfl) fullC29
private def fullS27 : List Block := t27 :: fullS28
private theorem fullC27 : Certified parent full fullS27 :=
  certCons (a := t27) (xs := fullS28)
    ⟨![[0,0,0,0,1],[327,205,102,0,542],[297,256,57,0,566],[689,550,57,0,1056]],![none,none,none,none],![46,61,39,21]⟩ (by rfl) fullC28
private def fullS26 : List Block := t26 :: fullS27
private theorem fullC26 : Certified parent full fullS26 :=
  certCons (a := t26) (xs := fullS27)
    ⟨![[253,314,145,0,464],[971,1031,480,0,1046],[9,6,7,0,4],[559,1282,135,0,1552]],![none,none,none,none],![17,67,153,69]⟩ (by rfl) fullC27
private def fullS25 : List Block := t25 :: fullS26
private theorem fullC25 : Certified parent full fullS25 :=
  certCons (a := t25) (xs := fullS26)
    ⟨![[4,7,0,0,7],[0,0,0,0,1],[1343,2654,135,0,2924],[689,550,57,0,1056]],![none,none,none,none],![75,175,40,101]⟩ (by rfl) fullC26
private def fullS24 : List Block := t24 :: fullS25
private theorem fullC24 : Certified parent full fullS24 :=
  certCons (a := t24) (xs := fullS25)
    ⟨![[11,2,7,0,4],[64,11,42,0,51],[2,9,0,11,4],[13,2,7,0,4]],![none,none,none,none],![10,117,23,0]⟩ (by rfl) fullC25
private def fullS23 : List Block := t23 :: fullS24
private theorem fullC23 : Certified parent full fullS23 :=
  certCons (a := t23) (xs := fullS24)
    ⟨![[13,2,7,0,4],[11,2,7,0,4],[64,11,42,0,51],[205,64,105,0,130]],![none,none,none,none],![129,15,41,24]⟩ (by rfl) fullC24
private def fullS22 : List Block := t22 :: fullS23
private theorem fullC22 : Certified parent full fullS22 :=
  certCons (a := t22) (xs := fullS23)
    ⟨![[4,3,0,0,5],[1,0,0,0,0],[51,22,21,0,74],[13,2,7,0,4]],![none,none,none,none],![29,11,9,42]⟩ (by rfl) fullC23
private def fullS21 : List Block := t21 :: fullS22
private theorem fullC21 : Certified parent full fullS21 :=
  certCons (a := t21) (xs := fullS22)
    ⟨![[559,1282,135,0,1552],[327,205,102,0,542],[297,256,57,0,566],[0,0,0,0,1]],![none,none,none,none],![27,61,45,154]⟩ (by rfl) fullC22
private def fullS20 : List Block := t20 :: fullS21
private theorem fullC20 : Certified parent full fullS20 :=
  certCons (a := t20) (xs := fullS21)
    ⟨![[2701,1786,261,0,2308],[179,86,63,0,176],[205,64,105,0,130],[13,2,7,0,4]],![none,none,none,none],![15,92,12,47]⟩ (by rfl) fullC21
private def fullS19 : List Block := t19 :: fullS20
private theorem fullC19 : Certified parent full fullS19 :=
  certCons (a := t19) (xs := fullS20)
    ⟨![[4,3,0,0,5],[179,86,63,0,176],[8,5,0,0,5],[13,2,7,0,4]],![none,none,none,none],![12,9,11,77]⟩ (by rfl) fullC20
private def fullS18 : List Block := t18 :: fullS19
private theorem fullC18 : Certified parent full fullS18 :=
  certCons (a := t18) (xs := fullS19)
    ⟨![[163,64,147,0,130],[0,0,0,0,1],[9,2,11,0,4],[64,11,42,0,51]],![none,none,none,none],![64,55,38,7]⟩ (by rfl) fullC19
private def fullS17 : List Block := t17 :: fullS18
private theorem fullC17 : Certified parent full fullS17 :=
  certCons (a := t17) (xs := fullS18)
    ⟨![[971,1031,480,0,1046],[559,1282,135,0,1552],[267,440,75,0,394],[9,6,7,0,4]],![none,none,none,none],![76,74,26,152]⟩ (by rfl) fullC18
private def fullS16 : List Block := t16 :: fullS17
private theorem fullC16 : Certified parent full fullS16 :=
  certCons (a := t16) (xs := fullS17)
    ⟨![[327,205,102,0,542],[1133,806,261,0,1328],[689,550,57,0,1056],[1193,704,351,0,1280]],![none,none,none,none],![34,13,157,46]⟩ (by rfl) fullC17
private def fullS15 : List Block := t15 :: fullS16
private theorem fullC15 : Certified parent full fullS15 :=
  certCons (a := t15) (xs := fullS16)
    ⟨![[64,11,42,0,51],[179,86,63,0,176],[13,2,7,0,4],[205,64,105,0,130]],![none,none,none,none],![20,23,137,56]⟩ (by rfl) fullC16
private def fullS14 : List Block := t14 :: fullS15
private theorem fullC14 : Certified parent full fullS14 :=
  certCons (a := t14) (xs := fullS15)
    ⟨![[2701,1786,261,0,2308],[179,86,63,0,176],[689,550,57,0,1056],[1193,704,351,0,1280]],![none,none,none,none],![13,34,47,8]⟩ (by rfl) fullC15
private def fullS13 : List Block := t13 :: fullS14
private theorem fullC13 : Certified parent full fullS13 :=
  certCons (a := t13) (xs := fullS14)
    ⟨![[1193,704,351,0,1280],[689,550,57,0,1056],[327,205,102,0,542],[179,86,63,0,176]],![none,none,none,none],![31,149,14,16]⟩ (by rfl) fullC14
private def fullS12 : List Block := t12 :: fullS13
private theorem fullC12 : Certified parent full fullS12 :=
  certCons (a := t12) (xs := fullS13)
    ⟨![[179,86,63,0,176],[8,5,0,0,5],[13,2,7,0,4],[2701,1786,261,0,2308]],![none,none,none,none],![98,20,8,19]⟩ (by rfl) fullC13
private def fullS11 : List Block := t11 :: fullS12
private theorem fullC11 : Certified parent full fullS11 :=
  certCons (a := t11) (xs := fullS12)
    ⟨![[179,86,63,0,176],[4,3,0,0,5],[51,22,21,0,74],[13,2,7,0,4]],![none,none,none,none],![22,56,19,52]⟩ (by rfl) fullC12
private def fullS10 : List Block := t10 :: fullS11
private theorem fullC10 : Certified parent full fullS10 :=
  certCons (a := t10) (xs := fullS11)
    ⟨![[51,22,21,0,74],[13,2,7,0,4],[2,9,0,11,4],[64,11,42,0,51]],![none,none,none,none],![24,37,56,29]⟩ (by rfl) fullC11
private def fullS9 : List Block := t9 :: fullS10
private theorem fullC9 : Certified parent full fullS9 :=
  certCons (a := t9) (xs := fullS10)
    ⟨![[1,0,0,0,0],[8,5,0,0,5],[13,2,7,0,4],[4,3,0,0,5]],![none,none,some ⟨⟨0,1,-1⟩,-45864⟩,none],![19,22,0,2]⟩ (by rfl) fullC10
private def fullS8 : List Block := t8 :: fullS9
private theorem fullC8 : Certified parent full fullS8 :=
  certCons (a := t8) (xs := fullS9)
    ⟨![[179,86,63,0,176],[8,5,0,0,5],[2701,1786,261,0,2308],[689,550,57,0,1056]],![none,none,none,none],![177,14,77,12]⟩ (by rfl) fullC9
private def fullS7 : List Block := t7 :: fullS8
private theorem fullC7 : Certified parent full fullS7 :=
  certCons (a := t7) (xs := fullS8)
    ⟨![[163,64,147,0,130],[137,86,105,0,176],[9,2,11,0,4],[0,0,0,0,1]],![none,none,none,none],![5,18,38,53]⟩ (by rfl) fullC8
private def fullS6 : List Block := t6 :: fullS7
private theorem fullC6 : Certified parent full fullS6 :=
  certCons (a := t6) (xs := fullS7)
    ⟨![[0,0,0,0,1],[51,22,21,0,74],[137,86,105,0,176],[327,205,102,0,542]],![none,none,none,none],![146,63,39,4]⟩ (by rfl) fullC7
private def fullS5 : List Block := t5 :: fullS6
private theorem fullC5 : Certified parent full fullS5 :=
  certCons (a := t5) (xs := fullS6)
    ⟨![[0,0,0,0,1],[137,86,105,0,176],[9,2,11,0,4],[253,314,145,0,464]],![none,none,none,none],![53,70,63,7]⟩ (by rfl) fullC6
private def fullS4 : List Block := t4 :: fullS5
private theorem fullC4 : Certified parent full fullS4 :=
  certCons (a := t4) (xs := fullS5)
    ⟨![[64,11,42,0,51],[51,22,21,0,74],[137,86,105,0,176],[0,0,0,0,1]],![none,none,none,none],![6,38,37,134]⟩ (by rfl) fullC5
private def fullS3 : List Block := t3 :: fullS4
private theorem fullC3 : Certified parent full fullS3 :=
  certCons (a := t3) (xs := fullS4)
    ⟨![[0,0,1,0,0],[559,1282,135,0,1552],[0,1,0,0,0],[0,0,0,0,1]],![none,some ⟨⟨-1,0,-1⟩,-45864⟩,none,none],![100,0,48,49]⟩ (by rfl) fullC4
private def fullS2 : List Block := t2 :: fullS3
private theorem fullC2 : Certified parent full fullS2 :=
  certCons (a := t2) (xs := fullS3)
    ⟨![[1,0,0,0,0],[8,5,0,0,5],[4,5,0,0,3],[13,2,7,0,4]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![85,1,9,0]⟩ (by rfl) fullC3
private def fullS1 : List Block := t1 :: fullS2
private theorem fullC1 : Certified parent full fullS1 :=
  certCons (a := t1) (xs := fullS2)
    ⟨![[1,0,0,0,0],[13,2,7,0,4],[4,5,0,0,3],[9,6,7,0,4]],![none,none,none,none],![28,66,103,2]⟩ (by rfl) fullC2
private def fullS0 : List Block := t0 :: fullS1
private theorem fullC0 : Certified parent full fullS0 :=
  certCons (a := t0) (xs := fullS1)
    ⟨![[64,11,42,0,51],[11,2,7,0,4],[2,9,0,11,4],[11,0,9,0,4]],![none,none,none,none],![116,62,128,24]⟩ (by rfl) fullC1

theorem full_cert : Certified parent full full := fullC0

private def cone0S121 : List Block := t121 :: []
private theorem cone0C121 : Certified band0 cone0 cone0S121 :=
  certCons (a := t121) (xs := [])
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],![some ⟨⟨0,0,-1⟩,-7644⟩,none,none,none],![0,12,14,18]⟩ (by rfl) certNil
private def cone0S120 : List Block := t120 :: cone0S121
private theorem cone0C120 : Certified band0 cone0 cone0S120 :=
  certCons (a := t120) (xs := cone0S121)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0]],![some ⟨⟨0,0,-1⟩,-7644⟩,none,none,none],![0,10,19,8]⟩ (by rfl) cone0C121
private def cone0S119 : List Block := t119 :: cone0S120
private theorem cone0C119 : Certified band0 cone0 cone0S119 :=
  certCons (a := t119) (xs := cone0S120)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,4,16,6]⟩ (by rfl) cone0C120
private def cone0S118 : List Block := t118 :: cone0S119
private theorem cone0C118 : Certified band0 cone0 cone0S118 :=
  certCons (a := t118) (xs := cone0S119)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,2,0,17]⟩ (by rfl) cone0C119
private def cone0S117 : List Block := t117 :: cone0S118
private theorem cone0C117 : Certified band0 cone0 cone0S117 :=
  certCons (a := t117) (xs := cone0S118)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,12],[1,0,0,0,12,0,0,0]],![some ⟨⟨2,0,-11⟩,-91728⟩,none,none,none],![0,7,9,14]⟩ (by rfl) cone0C118
private def cone0S116 : List Block := t116 :: cone0S117
private theorem cone0C116 : Certified band0 cone0 cone0S116 :=
  certCons (a := t116) (xs := cone0S117)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,1,0,0,0,12]],![some ⟨⟨2,0,-11⟩,-91728⟩,none,none,none],![0,12,15,19]⟩ (by rfl) cone0C117
private def cone0S115 : List Block := t115 :: cone0S116
private theorem cone0C115 : Certified band0 cone0 cone0S115 :=
  certCons (a := t115) (xs := cone0S116)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,12,0],[0,0,0,1,0,0,0,12]],![some ⟨⟨0,-2,-13⟩,-91728⟩,none,none,none],![0,5,12,11]⟩ (by rfl) cone0C116
private def cone0S114 : List Block := t114 :: cone0S115
private theorem cone0C114 : Certified band0 cone0 cone0S114 :=
  certCons (a := t114) (xs := cone0S115)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,12],[0,0,0,0,0,0,0,1]],![some ⟨⟨0,-2,-13⟩,-91728⟩,none,none,none],![0,14,19,13]⟩ (by rfl) cone0C115
private def cone0S113 : List Block := t113 :: cone0S114
private theorem cone0C113 : Certified band0 cone0 cone0S113 :=
  certCons (a := t113) (xs := cone0S114)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,0,0,1,0],[0,1,0,0,0,12,0,0],[0,0,1,0,0,0,12,0]],![some ⟨⟨-2,0,-11⟩,-91728⟩,none,none,none],![0,3,13,10]⟩ (by rfl) cone0C114
private def cone0S112 : List Block := t112 :: cone0S113
private theorem cone0C112 : Certified band0 cone0 cone0S112 :=
  certCons (a := t112) (xs := cone0S113)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,1,0,0,0,12,0,0]],![some ⟨⟨-2,0,-11⟩,-91728⟩,none,none,none],![0,8,11,18]⟩ (by rfl) cone0C113
private def cone0S111 : List Block := t111 :: cone0S112
private theorem cone0C111 : Certified band0 cone0 cone0S111 :=
  certCons (a := t111) (xs := cone0S112)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,12,0,0,0],[0,1,0,0,0,12,0,0]],![some ⟨⟨0,2,-9⟩,-91728⟩,none,none,none],![0,1,8,15]⟩ (by rfl) cone0C112
private def cone0S110 : List Block := t110 :: cone0S111
private theorem cone0C110 : Certified band0 cone0 cone0S110 :=
  certCons (a := t110) (xs := cone0S111)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,1,0,0,0,12,0,0],[0,0,0,0,0,1,0,0]],![some ⟨⟨0,2,-9⟩,-91728⟩,none,none,none],![0,10,18,9]⟩ (by rfl) cone0C111
private def cone0S109 : List Block := t109 :: cone0S110
private theorem cone0C109 : Certified band0 cone0 cone0S109 :=
  certCons (a := t109) (xs := cone0S110)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[1,0,0,0,12,0,0,0],[0,0,0,1,0,0,0,12]],![some ⟨⟨2,0,-11⟩,-91728⟩,none,none,none],![0,15,6,1]⟩ (by rfl) cone0C110
private def cone0S108 : List Block := t108 :: cone0S109
private theorem cone0C108 : Certified band0 cone0 cone0S108 :=
  certCons (a := t108) (xs := cone0S109)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,12],[0,0,0,1,0,0,0,0]],![some ⟨⟨2,0,-11⟩,-91728⟩,none,none,none],![0,4,17,7]⟩ (by rfl) cone0C109
private def cone0S107 : List Block := t107 :: cone0S108
private theorem cone0C107 : Certified band0 cone0 cone0S107 :=
  certCons (a := t107) (xs := cone0S108)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,12],[0,0,1,0,0,0,12,0]],![some ⟨⟨0,-2,-13⟩,-91728⟩,none,none,none],![0,13,3,4]⟩ (by rfl) cone0C108
private def cone0S106 : List Block := t106 :: cone0S107
private theorem cone0C106 : Certified band0 cone0 cone0S106 :=
  certCons (a := t106) (xs := cone0S107)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,12]],![some ⟨⟨0,-2,-13⟩,-91728⟩,none,none,none],![0,6,5,17]⟩ (by rfl) cone0C107
private def cone0S105 : List Block := t105 :: cone0S106
private theorem cone0C105 : Certified band0 cone0 cone0S105 :=
  certCons (a := t105) (xs := cone0S106)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,1,0,0,0,0,0],[0,0,1,0,0,0,12,0],[0,1,0,0,0,12,0,0]],![some ⟨⟨-2,0,-11⟩,-91728⟩,none,none,none],![0,11,2,5]⟩ (by rfl) cone0C106
private def cone0S104 : List Block := t104 :: cone0S105
private theorem cone0C104 : Certified band0 cone0 cone0S104 :=
  certCons (a := t104) (xs := cone0S105)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,12,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-2,0,-11⟩,-91728⟩,none,none,none],![0,0,16,3]⟩ (by rfl) cone0C105
private def cone0S103 : List Block := t103 :: cone0S104
private theorem cone0C103 : Certified band0 cone0 cone0S103 :=
  certCons (a := t103) (xs := cone0S104)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,12,0,0],[1,0,0,0,12,0,0,0]],![some ⟨⟨0,2,-9⟩,-91728⟩,none,none,none],![0,9,7,0]⟩ (by rfl) cone0C104
private def cone0S102 : List Block := t102 :: cone0S103
private theorem cone0C102 : Certified band0 cone0 cone0S102 :=
  certCons (a := t102) (xs := cone0S103)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,12,0,0]],![some ⟨⟨0,2,-9⟩,-91728⟩,none,none,none],![0,2,1,16]⟩ (by rfl) cone0C103

theorem cone0_cert : Certified band0 cone0 cone0 := cone0C102

private def cone1S141 : List Block := t141 :: []
private theorem cone1C141 : Certified band1 cone1 cone1S141 :=
  certCons (a := t141) (xs := [])
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],![some ⟨⟨-23,23,-20⟩,-680316⟩,none,none,none],![0,12,14,18]⟩ (by rfl) certNil
private def cone1S140 : List Block := t140 :: cone1S141
private theorem cone1C140 : Certified band1 cone1 cone1S140 :=
  certCons (a := t140) (xs := cone1S141)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0]],![some ⟨⟨-23,23,-20⟩,-680316⟩,none,none,none],![0,10,19,8]⟩ (by rfl) cone1C141
private def cone1S139 : List Block := t139 :: cone1S140
private theorem cone1C139 : Certified band1 cone1 cone1S139 :=
  certCons (a := t139) (xs := cone1S140)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,7644⟩,none,none,none],![0,4,16,6]⟩ (by rfl) cone1C140
private def cone1S138 : List Block := t138 :: cone1S139
private theorem cone1C138 : Certified band1 cone1 cone1S138 :=
  certCons (a := t138) (xs := cone1S139)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,7644⟩,none,none,none],![0,2,0,17]⟩ (by rfl) cone1C139
private def cone1S137 : List Block := t137 :: cone1S138
private theorem cone1C137 : Certified band1 cone1 cone1S137 :=
  certCons (a := t137) (xs := cone1S138)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1],[1,0,0,0,1,0,0,0]],![some ⟨⟨23,0,-3⟩,-110838⟩,none,none,none],![0,7,9,14]⟩ (by rfl) cone1C138
private def cone1S136 : List Block := t136 :: cone1S137
private theorem cone1C136 : Certified band1 cone1 cone1S136 :=
  certCons (a := t136) (xs := cone1S137)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,1,0,0,0,1]],![some ⟨⟨23,0,-3⟩,-110838⟩,none,none,none],![0,12,15,19]⟩ (by rfl) cone1C137
private def cone1S135 : List Block := t135 :: cone1S136
private theorem cone1C135 : Certified band1 cone1 cone1S135 :=
  certCons (a := t135) (xs := cone1S136)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨0,-23,-19⟩,-57330⟩,none,none,none],![0,5,12,11]⟩ (by rfl) cone1C136
private def cone1S134 : List Block := t134 :: cone1S135
private theorem cone1C134 : Certified band1 cone1 cone1S134 :=
  certCons (a := t134) (xs := cone1S135)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]],![some ⟨⟨0,-23,-19⟩,-57330⟩,none,none,none],![0,14,19,13]⟩ (by rfl) cone1C135
private def cone1S133 : List Block := t133 :: cone1S134
private theorem cone1C133 : Certified band1 cone1 cone1S133 :=
  certCons (a := t133) (xs := cone1S134)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,1,0,0,0,1,0,0],[0,0,1,0,0,0,1,0]],![some ⟨⟨-23,0,3⟩,-64974⟩,none,none,none],![0,3,13,10]⟩ (by rfl) cone1C134
private def cone1S132 : List Block := t132 :: cone1S133
private theorem cone1C132 : Certified band1 cone1 cone1S132 :=
  certCons (a := t132) (xs := cone1S133)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-23,0,3⟩,-64974⟩,none,none,none],![0,8,11,18]⟩ (by rfl) cone1C133
private def cone1S131 : List Block := t131 :: cone1S132
private theorem cone1C131 : Certified band1 cone1 cone1S131 :=
  certCons (a := t131) (xs := cone1S132)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨0,23,19⟩,-118482⟩,none,none,none],![0,1,8,15]⟩ (by rfl) cone1C132
private def cone1S130 : List Block := t130 :: cone1S131
private theorem cone1C130 : Certified band1 cone1 cone1S130 :=
  certCons (a := t130) (xs := cone1S131)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0],[0,0,0,0,0,1,0,0]],![some ⟨⟨0,23,19⟩,-118482⟩,none,none,none],![0,10,18,9]⟩ (by rfl) cone1C131
private def cone1S129 : List Block := t129 :: cone1S130
private theorem cone1C129 : Certified band1 cone1 cone1S129 :=
  certCons (a := t129) (xs := cone1S130)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[1,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨23,0,-3⟩,-110838⟩,none,none,none],![0,15,6,1]⟩ (by rfl) cone1C130
private def cone1S128 : List Block := t128 :: cone1S129
private theorem cone1C128 : Certified band1 cone1 cone1S128 :=
  certCons (a := t128) (xs := cone1S129)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,0,1,0,0,0,0]],![some ⟨⟨23,0,-3⟩,-110838⟩,none,none,none],![0,4,17,7]⟩ (by rfl) cone1C129
private def cone1S127 : List Block := t127 :: cone1S128
private theorem cone1C127 : Certified band1 cone1 cone1S127 :=
  certCons (a := t127) (xs := cone1S128)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,1,0,0,0,1,0]],![some ⟨⟨0,-23,-19⟩,-57330⟩,none,none,none],![0,13,3,4]⟩ (by rfl) cone1C128
private def cone1S126 : List Block := t126 :: cone1S127
private theorem cone1C126 : Certified band1 cone1 cone1S126 :=
  certCons (a := t126) (xs := cone1S127)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨0,-23,-19⟩,-57330⟩,none,none,none],![0,6,5,17]⟩ (by rfl) cone1C127
private def cone1S125 : List Block := t125 :: cone1S126
private theorem cone1C125 : Certified band1 cone1 cone1S125 :=
  certCons (a := t125) (xs := cone1S126)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,1,0,0,0,0,0],[0,0,1,0,0,0,1,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-23,0,3⟩,-64974⟩,none,none,none],![0,11,2,5]⟩ (by rfl) cone1C126
private def cone1S124 : List Block := t124 :: cone1S125
private theorem cone1C124 : Certified band1 cone1 cone1S124 :=
  certCons (a := t124) (xs := cone1S125)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-23,0,3⟩,-64974⟩,none,none,none],![0,0,16,3]⟩ (by rfl) cone1C125
private def cone1S123 : List Block := t123 :: cone1S124
private theorem cone1C123 : Certified band1 cone1 cone1S123 :=
  certCons (a := t123) (xs := cone1S124)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0],[1,0,0,0,1,0,0,0]],![some ⟨⟨0,23,19⟩,-118482⟩,none,none,none],![0,9,7,0]⟩ (by rfl) cone1C124
private def cone1S122 : List Block := t122 :: cone1S123
private theorem cone1C122 : Certified band1 cone1 cone1S122 :=
  certCons (a := t122) (xs := cone1S123)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨0,23,19⟩,-118482⟩,none,none,none],![0,2,1,16]⟩ (by rfl) cone1C123

theorem cone1_cert : Certified band1 cone1 cone1 := cone1C122

private def cone2S161 : List Block := t161 :: []
private theorem cone2C161 : Certified band2 cone2 cone2S161 :=
  certCons (a := t161) (xs := [])
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],![some ⟨⟨45,269,-152⟩,-8530704⟩,none,none,none],![0,12,14,18]⟩ (by rfl) certNil
private def cone2S160 : List Block := t160 :: cone2S161
private theorem cone2C160 : Certified band2 cone2 cone2S160 :=
  certCons (a := t160) (xs := cone2S161)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0]],![some ⟨⟨45,269,-152⟩,-8530704⟩,none,none,none],![0,10,19,8]⟩ (by rfl) cone2C161
private def cone2S159 : List Block := t159 :: cone2S160
private theorem cone2C159 : Certified band2 cone2 cone2S159 :=
  certCons (a := t159) (xs := cone2S160)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0]],![some ⟨⟨23,-23,20⟩,680316⟩,none,none,none],![0,4,16,6]⟩ (by rfl) cone2C160
private def cone2S158 : List Block := t158 :: cone2S159
private theorem cone2C158 : Certified band2 cone2 cone2S158 :=
  certCons (a := t158) (xs := cone2S159)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨23,-23,20⟩,680316⟩,none,none,none],![0,2,0,17]⟩ (by rfl) cone2C159
private def cone2S157 : List Block := t157 :: cone2S158
private theorem cone2C157 : Certified band2 cone2 cone2S157 :=
  certCons (a := t157) (xs := cone2S158)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1],[1,0,0,0,1,0,0,0]],![some ⟨⟨115,42,-57⟩,-1998906⟩,none,none,none],![0,7,9,14]⟩ (by rfl) cone2C158
private def cone2S156 : List Block := t156 :: cone2S157
private theorem cone2C156 : Certified band2 cone2 cone2S156 :=
  certCons (a := t156) (xs := cone2S157)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,1,0,0,0,1]],![some ⟨⟨115,42,-57⟩,-1998906⟩,none,none,none],![0,12,15,19]⟩ (by rfl) cone2C157
private def cone2S155 : List Block := t155 :: cone2S156
private theorem cone2C155 : Certified band2 cone2 cone2S155 :=
  certCons (a := t155) (xs := cone2S156)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-59,-98,-181⟩,-2136498⟩,none,none,none],![0,5,12,11]⟩ (by rfl) cone2C156
private def cone2S154 : List Block := t154 :: cone2S155
private theorem cone2C154 : Certified band2 cone2 cone2S154 :=
  certCons (a := t154) (xs := cone2S155)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]],![some ⟨⟨-59,-98,-181⟩,-2136498⟩,none,none,none],![0,14,19,13]⟩ (by rfl) cone2C155
private def cone2S153 : List Block := t153 :: cone2S154
private theorem cone2C153 : Certified band2 cone2 cone2S153 :=
  certCons (a := t153) (xs := cone2S154)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,0,0,1,0],[0,1,0,0,0,1,0,0],[0,0,1,0,0,0,1,0]],![some ⟨⟨-115,-42,57⟩,798798⟩,none,none,none],![0,3,13,10]⟩ (by rfl) cone2C154
private def cone2S152 : List Block := t152 :: cone2S153
private theorem cone2C152 : Certified band2 cone2 cone2S152 :=
  certCons (a := t152) (xs := cone2S153)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-115,-42,57⟩,798798⟩,none,none,none],![0,8,11,18]⟩ (by rfl) cone2C153
private def cone2S151 : List Block := t151 :: cone2S152
private theorem cone2C151 : Certified band2 cone2 cone2S151 :=
  certCons (a := t151) (xs := cone2S152)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨59,98,181⟩,936390⟩,none,none,none],![0,1,8,15]⟩ (by rfl) cone2C152
private def cone2S150 : List Block := t150 :: cone2S151
private theorem cone2C150 : Certified band2 cone2 cone2S150 :=
  certCons (a := t150) (xs := cone2S151)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0],[0,0,0,0,0,1,0,0]],![some ⟨⟨59,98,181⟩,936390⟩,none,none,none],![0,10,18,9]⟩ (by rfl) cone2C151
private def cone2S149 : List Block := t149 :: cone2S150
private theorem cone2C149 : Certified band2 cone2 cone2S149 :=
  certCons (a := t149) (xs := cone2S150)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[1,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨115,42,-57⟩,-1998906⟩,none,none,none],![0,15,6,1]⟩ (by rfl) cone2C150
private def cone2S148 : List Block := t148 :: cone2S149
private theorem cone2C148 : Certified band2 cone2 cone2S148 :=
  certCons (a := t148) (xs := cone2S149)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,0,1,0,0,0,0]],![some ⟨⟨115,42,-57⟩,-1998906⟩,none,none,none],![0,4,17,7]⟩ (by rfl) cone2C149
private def cone2S147 : List Block := t147 :: cone2S148
private theorem cone2C147 : Certified band2 cone2 cone2S147 :=
  certCons (a := t147) (xs := cone2S148)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,1,0,0,0,1,0]],![some ⟨⟨-59,-98,-181⟩,-2136498⟩,none,none,none],![0,13,3,4]⟩ (by rfl) cone2C148
private def cone2S146 : List Block := t146 :: cone2S147
private theorem cone2C146 : Certified band2 cone2 cone2S146 :=
  certCons (a := t146) (xs := cone2S147)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-59,-98,-181⟩,-2136498⟩,none,none,none],![0,6,5,17]⟩ (by rfl) cone2C147
private def cone2S145 : List Block := t145 :: cone2S146
private theorem cone2C145 : Certified band2 cone2 cone2S145 :=
  certCons (a := t145) (xs := cone2S146)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,1,0,0,0,0,0],[0,0,1,0,0,0,1,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-115,-42,57⟩,798798⟩,none,none,none],![0,11,2,5]⟩ (by rfl) cone2C146
private def cone2S144 : List Block := t144 :: cone2S145
private theorem cone2C144 : Certified band2 cone2 cone2S144 :=
  certCons (a := t144) (xs := cone2S145)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-115,-42,57⟩,798798⟩,none,none,none],![0,0,16,3]⟩ (by rfl) cone2C145
private def cone2S143 : List Block := t143 :: cone2S144
private theorem cone2C143 : Certified band2 cone2 cone2S143 :=
  certCons (a := t143) (xs := cone2S144)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0],[1,0,0,0,1,0,0,0]],![some ⟨⟨59,98,181⟩,936390⟩,none,none,none],![0,9,7,0]⟩ (by rfl) cone2C144
private def cone2S142 : List Block := t142 :: cone2S143
private theorem cone2C142 : Certified band2 cone2 cone2S142 :=
  certCons (a := t142) (xs := cone2S143)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨59,98,181⟩,936390⟩,none,none,none],![0,2,1,16]⟩ (by rfl) cone2C143

theorem cone2_cert : Certified band2 cone2 cone2 := cone2C142

private def cone3S181 : List Block := t181 :: []
private theorem cone3C181 : Certified band3 cone3 cone3S181 :=
  certCons (a := t181) (xs := [])
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],![some ⟨⟨0,1,-1⟩,-45864⟩,none,none,none],![0,12,14,18]⟩ (by rfl) certNil
private def cone3S180 : List Block := t180 :: cone3S181
private theorem cone3C180 : Certified band3 cone3 cone3S180 :=
  certCons (a := t180) (xs := cone3S181)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0]],![some ⟨⟨0,1,-1⟩,-45864⟩,none,none,none],![0,10,19,8]⟩ (by rfl) cone3C181
private def cone3S179 : List Block := t179 :: cone3S180
private theorem cone3C179 : Certified band3 cone3 cone3S179 :=
  certCons (a := t179) (xs := cone3S180)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0]],![some ⟨⟨-45,-269,152⟩,8530704⟩,none,none,none],![0,4,16,6]⟩ (by rfl) cone3C180
private def cone3S178 : List Block := t178 :: cone3S179
private theorem cone3C178 : Certified band3 cone3 cone3S178 :=
  certCons (a := t178) (xs := cone3S179)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-45,-269,152⟩,8530704⟩,none,none,none],![0,2,0,17]⟩ (by rfl) cone3C179
private def cone3S177 : List Block := t177 :: cone3S178
private theorem cone3C177 : Certified band3 cone3 cone3S177 :=
  certCons (a := t177) (xs := cone3S178)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1],[1,0,0,0,1,0,0,0]],![some ⟨⟨5,-3,0⟩,61152⟩,none,none,none],![0,7,9,14]⟩ (by rfl) cone3C178
private def cone3S176 : List Block := t176 :: cone3S177
private theorem cone3C176 : Certified band3 cone3 cone3S176 :=
  certCons (a := t176) (xs := cone3S177)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,1,0,0,0,1]],![some ⟨⟨5,-3,0⟩,61152⟩,none,none,none],![0,12,15,19]⟩ (by rfl) cone3C177
private def cone3S175 : List Block := t175 :: cone3S176
private theorem cone3C175 : Certified band3 cone3 cone3S175 :=
  certCons (a := t175) (xs := cone3S176)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-1,7,-16⟩,-489216⟩,none,none,none],![0,5,12,11]⟩ (by rfl) cone3C176
private def cone3S174 : List Block := t174 :: cone3S175
private theorem cone3C174 : Certified band3 cone3 cone3S174 :=
  certCons (a := t174) (xs := cone3S175)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]],![some ⟨⟨-1,7,-16⟩,-489216⟩,none,none,none],![0,14,19,13]⟩ (by rfl) cone3C175
private def cone3S173 : List Block := t173 :: cone3S174
private theorem cone3C173 : Certified band3 cone3 cone3S173 :=
  certCons (a := t173) (xs := cone3S174)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,0,0,1,0],[0,1,0,0,0,1,0,0],[0,0,1,0,0,0,1,0]],![some ⟨⟨-5,3,0⟩,-122304⟩,none,none,none],![0,3,13,10]⟩ (by rfl) cone3C174
private def cone3S172 : List Block := t172 :: cone3S173
private theorem cone3C172 : Certified band3 cone3 cone3S172 :=
  certCons (a := t172) (xs := cone3S173)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-5,3,0⟩,-122304⟩,none,none,none],![0,8,11,18]⟩ (by rfl) cone3C173
private def cone3S171 : List Block := t171 :: cone3S172
private theorem cone3C171 : Certified band3 cone3 cone3S171 :=
  certCons (a := t171) (xs := cone3S172)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨1,-7,16⟩,428064⟩,none,none,none],![0,1,8,15]⟩ (by rfl) cone3C172
private def cone3S170 : List Block := t170 :: cone3S171
private theorem cone3C170 : Certified band3 cone3 cone3S170 :=
  certCons (a := t170) (xs := cone3S171)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0],[0,0,0,0,0,1,0,0]],![some ⟨⟨1,-7,16⟩,428064⟩,none,none,none],![0,10,18,9]⟩ (by rfl) cone3C171
private def cone3S169 : List Block := t169 :: cone3S170
private theorem cone3C169 : Certified band3 cone3 cone3S169 :=
  certCons (a := t169) (xs := cone3S170)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[1,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨5,-3,0⟩,61152⟩,none,none,none],![0,15,6,1]⟩ (by rfl) cone3C170
private def cone3S168 : List Block := t168 :: cone3S169
private theorem cone3C168 : Certified band3 cone3 cone3S168 :=
  certCons (a := t168) (xs := cone3S169)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,0,1,0,0,0,0]],![some ⟨⟨5,-3,0⟩,61152⟩,none,none,none],![0,4,17,7]⟩ (by rfl) cone3C169
private def cone3S167 : List Block := t167 :: cone3S168
private theorem cone3C167 : Certified band3 cone3 cone3S167 :=
  certCons (a := t167) (xs := cone3S168)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,1,0,0,0,1,0]],![some ⟨⟨-1,7,-16⟩,-489216⟩,none,none,none],![0,13,3,4]⟩ (by rfl) cone3C168
private def cone3S166 : List Block := t166 :: cone3S167
private theorem cone3C166 : Certified band3 cone3 cone3S166 :=
  certCons (a := t166) (xs := cone3S167)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-1,7,-16⟩,-489216⟩,none,none,none],![0,6,5,17]⟩ (by rfl) cone3C167
private def cone3S165 : List Block := t165 :: cone3S166
private theorem cone3C165 : Certified band3 cone3 cone3S165 :=
  certCons (a := t165) (xs := cone3S166)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,1,0,0,0,0,0],[0,0,1,0,0,0,1,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-5,3,0⟩,-122304⟩,none,none,none],![0,11,2,5]⟩ (by rfl) cone3C166
private def cone3S164 : List Block := t164 :: cone3S165
private theorem cone3C164 : Certified band3 cone3 cone3S164 :=
  certCons (a := t164) (xs := cone3S165)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-5,3,0⟩,-122304⟩,none,none,none],![0,0,16,3]⟩ (by rfl) cone3C165
private def cone3S163 : List Block := t163 :: cone3S164
private theorem cone3C163 : Certified band3 cone3 cone3S163 :=
  certCons (a := t163) (xs := cone3S164)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0],[1,0,0,0,1,0,0,0]],![some ⟨⟨1,-7,16⟩,428064⟩,none,none,none],![0,9,7,0]⟩ (by rfl) cone3C164
private def cone3S162 : List Block := t162 :: cone3S163
private theorem cone3C162 : Certified band3 cone3 cone3S162 :=
  certCons (a := t162) (xs := cone3S163)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨1,-7,16⟩,428064⟩,none,none,none],![0,2,1,16]⟩ (by rfl) cone3C163

theorem cone3_cert : Certified band3 cone3 cone3 := cone3C162

#print axioms full_cert
#print axioms cone0_cert
#print axioms cone1_cert
#print axioms cone2_cert
#print axioms cone3_cert
end PolyHex.TileCert.P0
