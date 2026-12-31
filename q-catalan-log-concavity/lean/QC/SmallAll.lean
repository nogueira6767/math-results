import QC.Range.R000
import QC.Range.R001
import QC.Range.R002
import QC.Range.R003
import QC.Range.R004
import QC.Range.R005
import QC.Range.R006
import QC.Range.R007
import QC.Range.R008
import QC.Range.R009
import QC.Range.R010
import QC.Range.R011
import QC.Range.R012
import QC.Range.R013
import QC.Range.R014
import QC.Range.R015
import QC.Range.R016
import QC.Range.R017
import QC.Range.R018
import QC.Range.R019
import QC.Range.R020
import QC.Range.R021
import QC.Range.R022
import QC.Range.R023
import QC.Range.R024
import QC.Range.R025
import QC.Range.R026
import QC.Range.R027
import QC.Range.R028
import QC.Range.R029
import QC.Range.R030
import QC.Range.R031
import QC.Range.R032
import QC.Range.R033
import QC.Range.R034
import QC.Range.R035
import QC.Range.R036
import QC.Range.R037
import QC.Range.R038
import QC.Range.R039
import QC.Range.R040
import QC.Range.R041
import QC.Range.R042
import QC.Range.R043
import QC.Range.R044
import QC.Range.R045
import QC.Range.R046
import QC.Range.R047
import QC.Range.R048
import QC.Range.R049
import QC.Range.R050
import QC.Range.R051
import QC.Range.R052
import QC.Range.R053
import QC.Range.R054
import QC.Range.R055
import QC.Range.R056
import QC.Range.R057
import QC.Range.R058
import QC.Range.R059
import QC.Range.R060
import QC.Range.R061
import QC.Range.R062
import QC.Range.R063
import QC.Range.R064
import QC.Range.R065
import QC.Range.R066
import QC.Range.R067
import QC.Range.R068
import QC.Range.R069
import QC.Range.R070
import QC.Range.R071
import QC.Range.R072
import QC.Range.R073
import QC.Range.R074
import QC.Range.R075
import QC.Range.R076
import QC.Range.R077
import QC.Range.R078
import QC.Range.R079
import QC.Range.R080
import QC.Range.R081
import QC.Range.R082
import QC.Range.R083
import QC.Range.R084
import QC.Range.R085
import QC.Range.R086
import QC.Range.R087
import QC.Range.R088
import QC.Range.R089
import QC.Range.R090
import QC.Range.R091
import QC.Range.R092
import QC.Range.R093
import QC.Range.R094
import QC.Range.R095
import QC.Range.R096
import QC.Range.R097
import QC.Range.R098
import QC.Range.R099
import QC.Range.R100
import QC.Range.R101
import QC.Range.R102
import QC.Range.R103
import QC.Range.R104
import QC.Range.R105
import QC.Range.R106
import QC.Range.R107
import QC.Range.R108
import QC.Range.R109
import QC.Range.R110
import QC.Range.R111
import QC.Range.R112
import QC.Range.R113
import QC.Range.R114
import QC.Range.R115
import QC.Range.R116
import QC.Range.R117
import QC.Range.R118
import QC.Range.R119

namespace QCat

/-- every `n` from 21 to 500 -/
theorem good_small {n : ℕ} (h1 : 21 ≤ n) (h2 : n ≤ 500) : Good n := by
  interval_cases n
  · exact good_21
  · exact good_22
  · exact good_23
  · exact good_24
  · exact good_25
  · exact good_26
  · exact good_27
  · exact good_28
  · exact good_29
  · exact good_30
  · exact good_31
  · exact good_32
  · exact good_33
  · exact good_34
  · exact good_35
  · exact good_36
  · exact good_37
  · exact good_38
  · exact good_39
  · exact good_40
  · exact good_41
  · exact good_42
  · exact good_43
  · exact good_44
  · exact good_45
  · exact good_46
  · exact good_47
  · exact good_48
  · exact good_49
  · exact good_50
  · exact good_51
  · exact good_52
  · exact good_53
  · exact good_54
  · exact good_55
  · exact good_56
  · exact good_57
  · exact good_58
  · exact good_59
  · exact good_60
  · exact good_61
  · exact good_62
  · exact good_63
  · exact good_64
  · exact good_65
  · exact good_66
  · exact good_67
  · exact good_68
  · exact good_69
  · exact good_70
  · exact good_71
  · exact good_72
  · exact good_73
  · exact good_74
  · exact good_75
  · exact good_76
  · exact good_77
  · exact good_78
  · exact good_79
  · exact good_80
  · exact good_81
  · exact good_82
  · exact good_83
  · exact good_84
  · exact good_85
  · exact good_86
  · exact good_87
  · exact good_88
  · exact good_89
  · exact good_90
  · exact good_91
  · exact good_92
  · exact good_93
  · exact good_94
  · exact good_95
  · exact good_96
  · exact good_97
  · exact good_98
  · exact good_99
  · exact good_100
  · exact good_101
  · exact good_102
  · exact good_103
  · exact good_104
  · exact good_105
  · exact good_106
  · exact good_107
  · exact good_108
  · exact good_109
  · exact good_110
  · exact good_111
  · exact good_112
  · exact good_113
  · exact good_114
  · exact good_115
  · exact good_116
  · exact good_117
  · exact good_118
  · exact good_119
  · exact good_120
  · exact good_121
  · exact good_122
  · exact good_123
  · exact good_124
  · exact good_125
  · exact good_126
  · exact good_127
  · exact good_128
  · exact good_129
  · exact good_130
  · exact good_131
  · exact good_132
  · exact good_133
  · exact good_134
  · exact good_135
  · exact good_136
  · exact good_137
  · exact good_138
  · exact good_139
  · exact good_140
  · exact good_141
  · exact good_142
  · exact good_143
  · exact good_144
  · exact good_145
  · exact good_146
  · exact good_147
  · exact good_148
  · exact good_149
  · exact good_150
  · exact good_151
  · exact good_152
  · exact good_153
  · exact good_154
  · exact good_155
  · exact good_156
  · exact good_157
  · exact good_158
  · exact good_159
  · exact good_160
  · exact good_161
  · exact good_162
  · exact good_163
  · exact good_164
  · exact good_165
  · exact good_166
  · exact good_167
  · exact good_168
  · exact good_169
  · exact good_170
  · exact good_171
  · exact good_172
  · exact good_173
  · exact good_174
  · exact good_175
  · exact good_176
  · exact good_177
  · exact good_178
  · exact good_179
  · exact good_180
  · exact good_181
  · exact good_182
  · exact good_183
  · exact good_184
  · exact good_185
  · exact good_186
  · exact good_187
  · exact good_188
  · exact good_189
  · exact good_190
  · exact good_191
  · exact good_192
  · exact good_193
  · exact good_194
  · exact good_195
  · exact good_196
  · exact good_197
  · exact good_198
  · exact good_199
  · exact good_200
  · exact good_201
  · exact good_202
  · exact good_203
  · exact good_204
  · exact good_205
  · exact good_206
  · exact good_207
  · exact good_208
  · exact good_209
  · exact good_210
  · exact good_211
  · exact good_212
  · exact good_213
  · exact good_214
  · exact good_215
  · exact good_216
  · exact good_217
  · exact good_218
  · exact good_219
  · exact good_220
  · exact good_221
  · exact good_222
  · exact good_223
  · exact good_224
  · exact good_225
  · exact good_226
  · exact good_227
  · exact good_228
  · exact good_229
  · exact good_230
  · exact good_231
  · exact good_232
  · exact good_233
  · exact good_234
  · exact good_235
  · exact good_236
  · exact good_237
  · exact good_238
  · exact good_239
  · exact good_240
  · exact good_241
  · exact good_242
  · exact good_243
  · exact good_244
  · exact good_245
  · exact good_246
  · exact good_247
  · exact good_248
  · exact good_249
  · exact good_250
  · exact good_251
  · exact good_252
  · exact good_253
  · exact good_254
  · exact good_255
  · exact good_256
  · exact good_257
  · exact good_258
  · exact good_259
  · exact good_260
  · exact good_261
  · exact good_262
  · exact good_263
  · exact good_264
  · exact good_265
  · exact good_266
  · exact good_267
  · exact good_268
  · exact good_269
  · exact good_270
  · exact good_271
  · exact good_272
  · exact good_273
  · exact good_274
  · exact good_275
  · exact good_276
  · exact good_277
  · exact good_278
  · exact good_279
  · exact good_280
  · exact good_281
  · exact good_282
  · exact good_283
  · exact good_284
  · exact good_285
  · exact good_286
  · exact good_287
  · exact good_288
  · exact good_289
  · exact good_290
  · exact good_291
  · exact good_292
  · exact good_293
  · exact good_294
  · exact good_295
  · exact good_296
  · exact good_297
  · exact good_298
  · exact good_299
  · exact good_300
  · exact good_301
  · exact good_302
  · exact good_303
  · exact good_304
  · exact good_305
  · exact good_306
  · exact good_307
  · exact good_308
  · exact good_309
  · exact good_310
  · exact good_311
  · exact good_312
  · exact good_313
  · exact good_314
  · exact good_315
  · exact good_316
  · exact good_317
  · exact good_318
  · exact good_319
  · exact good_320
  · exact good_321
  · exact good_322
  · exact good_323
  · exact good_324
  · exact good_325
  · exact good_326
  · exact good_327
  · exact good_328
  · exact good_329
  · exact good_330
  · exact good_331
  · exact good_332
  · exact good_333
  · exact good_334
  · exact good_335
  · exact good_336
  · exact good_337
  · exact good_338
  · exact good_339
  · exact good_340
  · exact good_341
  · exact good_342
  · exact good_343
  · exact good_344
  · exact good_345
  · exact good_346
  · exact good_347
  · exact good_348
  · exact good_349
  · exact good_350
  · exact good_351
  · exact good_352
  · exact good_353
  · exact good_354
  · exact good_355
  · exact good_356
  · exact good_357
  · exact good_358
  · exact good_359
  · exact good_360
  · exact good_361
  · exact good_362
  · exact good_363
  · exact good_364
  · exact good_365
  · exact good_366
  · exact good_367
  · exact good_368
  · exact good_369
  · exact good_370
  · exact good_371
  · exact good_372
  · exact good_373
  · exact good_374
  · exact good_375
  · exact good_376
  · exact good_377
  · exact good_378
  · exact good_379
  · exact good_380
  · exact good_381
  · exact good_382
  · exact good_383
  · exact good_384
  · exact good_385
  · exact good_386
  · exact good_387
  · exact good_388
  · exact good_389
  · exact good_390
  · exact good_391
  · exact good_392
  · exact good_393
  · exact good_394
  · exact good_395
  · exact good_396
  · exact good_397
  · exact good_398
  · exact good_399
  · exact good_400
  · exact good_401
  · exact good_402
  · exact good_403
  · exact good_404
  · exact good_405
  · exact good_406
  · exact good_407
  · exact good_408
  · exact good_409
  · exact good_410
  · exact good_411
  · exact good_412
  · exact good_413
  · exact good_414
  · exact good_415
  · exact good_416
  · exact good_417
  · exact good_418
  · exact good_419
  · exact good_420
  · exact good_421
  · exact good_422
  · exact good_423
  · exact good_424
  · exact good_425
  · exact good_426
  · exact good_427
  · exact good_428
  · exact good_429
  · exact good_430
  · exact good_431
  · exact good_432
  · exact good_433
  · exact good_434
  · exact good_435
  · exact good_436
  · exact good_437
  · exact good_438
  · exact good_439
  · exact good_440
  · exact good_441
  · exact good_442
  · exact good_443
  · exact good_444
  · exact good_445
  · exact good_446
  · exact good_447
  · exact good_448
  · exact good_449
  · exact good_450
  · exact good_451
  · exact good_452
  · exact good_453
  · exact good_454
  · exact good_455
  · exact good_456
  · exact good_457
  · exact good_458
  · exact good_459
  · exact good_460
  · exact good_461
  · exact good_462
  · exact good_463
  · exact good_464
  · exact good_465
  · exact good_466
  · exact good_467
  · exact good_468
  · exact good_469
  · exact good_470
  · exact good_471
  · exact good_472
  · exact good_473
  · exact good_474
  · exact good_475
  · exact good_476
  · exact good_477
  · exact good_478
  · exact good_479
  · exact good_480
  · exact good_481
  · exact good_482
  · exact good_483
  · exact good_484
  · exact good_485
  · exact good_486
  · exact good_487
  · exact good_488
  · exact good_489
  · exact good_490
  · exact good_491
  · exact good_492
  · exact good_493
  · exact good_494
  · exact good_495
  · exact good_496
  · exact good_497
  · exact good_498
  · exact good_499
  · exact good_500

end QCat
