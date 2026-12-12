import Conjectures.NoThreeInLine.Prellberg.Spatial

/-! The 100 disjoint groups of cells cover every pair of indices needed
by the spatial proof. This module is independent of the method of evaluation. -/
namespace Wavefront.Prellberg
open Check

structure Results : Prop where
  b000 : block 0 0 = true
  b010 : block 1 0 = true
  b020 : block 2 0 = true
  b030 : block 3 0 = true
  b040 : block 4 0 = true
  b050 : block 5 0 = true
  b060 : block 6 0 = true
  b070 : block 7 0 = true
  b080 : block 8 0 = true
  b090 : block 9 0 = true
  b100 : block 10 0 = true
  b101 : block 10 1 = true
  b110 : block 11 0 = true
  b111 : block 11 1 = true
  b120 : block 12 0 = true
  b121 : block 12 1 = true
  b130 : block 13 0 = true
  b131 : block 13 1 = true
  b140 : block 14 0 = true
  b141 : block 14 1 = true
  b150 : block 15 0 = true
  b151 : block 15 1 = true
  b160 : block 16 0 = true
  b161 : block 16 1 = true
  b170 : block 17 0 = true
  b171 : block 17 1 = true
  b180 : block 18 0 = true
  b181 : block 18 1 = true
  b190 : block 19 0 = true
  b191 : block 19 1 = true
  b200 : block 20 0 = true
  b201 : block 20 1 = true
  b202 : block 20 2 = true
  b210 : block 21 0 = true
  b211 : block 21 1 = true
  b212 : block 21 2 = true
  b220 : block 22 0 = true
  b221 : block 22 1 = true
  b222 : block 22 2 = true
  b230 : block 23 0 = true
  b231 : block 23 1 = true
  b232 : block 23 2 = true
  b240 : block 24 0 = true
  b241 : block 24 1 = true
  b242 : block 24 2 = true
  b250 : block 25 0 = true
  b251 : block 25 1 = true
  b252 : block 25 2 = true
  b260 : block 26 0 = true
  b261 : block 26 1 = true
  b262 : block 26 2 = true
  b270 : block 27 0 = true
  b271 : block 27 1 = true
  b272 : block 27 2 = true
  b280 : block 28 0 = true
  b281 : block 28 1 = true
  b282 : block 28 2 = true
  b290 : block 29 0 = true
  b291 : block 29 1 = true
  b292 : block 29 2 = true
  b300 : block 30 0 = true
  b301 : block 30 1 = true
  b302 : block 30 2 = true
  b303 : block 30 3 = true
  b310 : block 31 0 = true
  b311 : block 31 1 = true
  b312 : block 31 2 = true
  b313 : block 31 3 = true
  b320 : block 32 0 = true
  b321 : block 32 1 = true
  b322 : block 32 2 = true
  b323 : block 32 3 = true
  b330 : block 33 0 = true
  b331 : block 33 1 = true
  b332 : block 33 2 = true
  b333 : block 33 3 = true
  b340 : block 34 0 = true
  b341 : block 34 1 = true
  b342 : block 34 2 = true
  b343 : block 34 3 = true
  b350 : block 35 0 = true
  b351 : block 35 1 = true
  b352 : block 35 2 = true
  b353 : block 35 3 = true
  b360 : block 36 0 = true
  b361 : block 36 1 = true
  b362 : block 36 2 = true
  b363 : block 36 3 = true
  b370 : block 37 0 = true
  b371 : block 37 1 = true
  b372 : block 37 2 = true
  b373 : block 37 3 = true
  b380 : block 38 0 = true
  b381 : block 38 1 = true
  b382 : block 38 2 = true
  b383 : block 38 3 = true
  b390 : block 39 0 = true
  b391 : block 39 1 = true
  b392 : block 39 2 = true
  b393 : block 39 3 = true

set_option maxHeartbeats 8000000 in
theorem Results.all (h : Results) : AllBlocks := by
  intro j g he
  fin_cases j <;> fin_cases g
  · exact h.b000
  · exact ((by decide : ¬10*1 ≤ 0) he).elim
  · exact ((by decide : ¬10*2 ≤ 0) he).elim
  · exact ((by decide : ¬10*3 ≤ 0) he).elim
  · exact h.b010
  · exact ((by decide : ¬10*1 ≤ 1) he).elim
  · exact ((by decide : ¬10*2 ≤ 1) he).elim
  · exact ((by decide : ¬10*3 ≤ 1) he).elim
  · exact h.b020
  · exact ((by decide : ¬10*1 ≤ 2) he).elim
  · exact ((by decide : ¬10*2 ≤ 2) he).elim
  · exact ((by decide : ¬10*3 ≤ 2) he).elim
  · exact h.b030
  · exact ((by decide : ¬10*1 ≤ 3) he).elim
  · exact ((by decide : ¬10*2 ≤ 3) he).elim
  · exact ((by decide : ¬10*3 ≤ 3) he).elim
  · exact h.b040
  · exact ((by decide : ¬10*1 ≤ 4) he).elim
  · exact ((by decide : ¬10*2 ≤ 4) he).elim
  · exact ((by decide : ¬10*3 ≤ 4) he).elim
  · exact h.b050
  · exact ((by decide : ¬10*1 ≤ 5) he).elim
  · exact ((by decide : ¬10*2 ≤ 5) he).elim
  · exact ((by decide : ¬10*3 ≤ 5) he).elim
  · exact h.b060
  · exact ((by decide : ¬10*1 ≤ 6) he).elim
  · exact ((by decide : ¬10*2 ≤ 6) he).elim
  · exact ((by decide : ¬10*3 ≤ 6) he).elim
  · exact h.b070
  · exact ((by decide : ¬10*1 ≤ 7) he).elim
  · exact ((by decide : ¬10*2 ≤ 7) he).elim
  · exact ((by decide : ¬10*3 ≤ 7) he).elim
  · exact h.b080
  · exact ((by decide : ¬10*1 ≤ 8) he).elim
  · exact ((by decide : ¬10*2 ≤ 8) he).elim
  · exact ((by decide : ¬10*3 ≤ 8) he).elim
  · exact h.b090
  · exact ((by decide : ¬10*1 ≤ 9) he).elim
  · exact ((by decide : ¬10*2 ≤ 9) he).elim
  · exact ((by decide : ¬10*3 ≤ 9) he).elim
  · exact h.b100
  · exact h.b101
  · exact ((by decide : ¬10*2 ≤ 10) he).elim
  · exact ((by decide : ¬10*3 ≤ 10) he).elim
  · exact h.b110
  · exact h.b111
  · exact ((by decide : ¬10*2 ≤ 11) he).elim
  · exact ((by decide : ¬10*3 ≤ 11) he).elim
  · exact h.b120
  · exact h.b121
  · exact ((by decide : ¬10*2 ≤ 12) he).elim
  · exact ((by decide : ¬10*3 ≤ 12) he).elim
  · exact h.b130
  · exact h.b131
  · exact ((by decide : ¬10*2 ≤ 13) he).elim
  · exact ((by decide : ¬10*3 ≤ 13) he).elim
  · exact h.b140
  · exact h.b141
  · exact ((by decide : ¬10*2 ≤ 14) he).elim
  · exact ((by decide : ¬10*3 ≤ 14) he).elim
  · exact h.b150
  · exact h.b151
  · exact ((by decide : ¬10*2 ≤ 15) he).elim
  · exact ((by decide : ¬10*3 ≤ 15) he).elim
  · exact h.b160
  · exact h.b161
  · exact ((by decide : ¬10*2 ≤ 16) he).elim
  · exact ((by decide : ¬10*3 ≤ 16) he).elim
  · exact h.b170
  · exact h.b171
  · exact ((by decide : ¬10*2 ≤ 17) he).elim
  · exact ((by decide : ¬10*3 ≤ 17) he).elim
  · exact h.b180
  · exact h.b181
  · exact ((by decide : ¬10*2 ≤ 18) he).elim
  · exact ((by decide : ¬10*3 ≤ 18) he).elim
  · exact h.b190
  · exact h.b191
  · exact ((by decide : ¬10*2 ≤ 19) he).elim
  · exact ((by decide : ¬10*3 ≤ 19) he).elim
  · exact h.b200
  · exact h.b201
  · exact h.b202
  · exact ((by decide : ¬10*3 ≤ 20) he).elim
  · exact h.b210
  · exact h.b211
  · exact h.b212
  · exact ((by decide : ¬10*3 ≤ 21) he).elim
  · exact h.b220
  · exact h.b221
  · exact h.b222
  · exact ((by decide : ¬10*3 ≤ 22) he).elim
  · exact h.b230
  · exact h.b231
  · exact h.b232
  · exact ((by decide : ¬10*3 ≤ 23) he).elim
  · exact h.b240
  · exact h.b241
  · exact h.b242
  · exact ((by decide : ¬10*3 ≤ 24) he).elim
  · exact h.b250
  · exact h.b251
  · exact h.b252
  · exact ((by decide : ¬10*3 ≤ 25) he).elim
  · exact h.b260
  · exact h.b261
  · exact h.b262
  · exact ((by decide : ¬10*3 ≤ 26) he).elim
  · exact h.b270
  · exact h.b271
  · exact h.b272
  · exact ((by decide : ¬10*3 ≤ 27) he).elim
  · exact h.b280
  · exact h.b281
  · exact h.b282
  · exact ((by decide : ¬10*3 ≤ 28) he).elim
  · exact h.b290
  · exact h.b291
  · exact h.b292
  · exact ((by decide : ¬10*3 ≤ 29) he).elim
  · exact h.b300
  · exact h.b301
  · exact h.b302
  · exact h.b303
  · exact h.b310
  · exact h.b311
  · exact h.b312
  · exact h.b313
  · exact h.b320
  · exact h.b321
  · exact h.b322
  · exact h.b323
  · exact h.b330
  · exact h.b331
  · exact h.b332
  · exact h.b333
  · exact h.b340
  · exact h.b341
  · exact h.b342
  · exact h.b343
  · exact h.b350
  · exact h.b351
  · exact h.b352
  · exact h.b353
  · exact h.b360
  · exact h.b361
  · exact h.b362
  · exact h.b363
  · exact h.b370
  · exact h.b371
  · exact h.b372
  · exact h.b373
  · exact h.b380
  · exact h.b381
  · exact h.b382
  · exact h.b383
  · exact h.b390
  · exact h.b391
  · exact h.b392
  · exact h.b393

end Wavefront.Prellberg
