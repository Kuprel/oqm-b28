import InsetStrictStoreCol0000
import InsetStrictStoreCol0064
import InsetStrictStoreCol0128
import InsetStrictStoreCol0192
import InsetStrictStoreCol0256
import InsetStrictStoreCol0320
import InsetStrictStoreCol0384
import InsetStrictStoreCol0448
import InsetStrictStoreCol0512
import InsetStrictStoreCol0576

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

namespace Theory.KitaevCut.Inset.Machine.StrictStorage

theorem allCol : ∀ i < 635, passCol i = true :=
  Guard.complete passCol 635 (Guard.join passCol 0 316 319
   (Guard.join passCol 0 156 160
   (Guard.join passCol 0 76 80
   (Guard.join passCol 0 36 40
   (Guard.join passCol 0 16 20
   (Guard.join passCol 0 8 8
   (Guard.join passCol 0 4 4
   groupCol0
   groupCol4)
   (Guard.join passCol 8 4 4
   groupCol8
   groupCol12))
   (Guard.join passCol 16 8 12
   (Guard.join passCol 16 4 4
   groupCol16
   groupCol20)
   (Guard.join passCol 24 4 8
   groupCol24
   (Guard.join passCol 28 4 4
   groupCol28
   groupCol32))))
   (Guard.join passCol 36 20 20
   (Guard.join passCol 36 8 12
   (Guard.join passCol 36 4 4
   groupCol36
   groupCol40)
   (Guard.join passCol 44 4 8
   groupCol44
   (Guard.join passCol 48 4 4
   groupCol48
   groupCol52)))
   (Guard.join passCol 56 8 12
   (Guard.join passCol 56 4 4
   groupCol56
   groupCol60)
   (Guard.join passCol 64 4 8
   groupCol64
   (Guard.join passCol 68 4 4
   groupCol68
   groupCol72)))))
   (Guard.join passCol 76 40 40
   (Guard.join passCol 76 20 20
   (Guard.join passCol 76 8 12
   (Guard.join passCol 76 4 4
   groupCol76
   groupCol80)
   (Guard.join passCol 84 4 8
   groupCol84
   (Guard.join passCol 88 4 4
   groupCol88
   groupCol92)))
   (Guard.join passCol 96 8 12
   (Guard.join passCol 96 4 4
   groupCol96
   groupCol100)
   (Guard.join passCol 104 4 8
   groupCol104
   (Guard.join passCol 108 4 4
   groupCol108
   groupCol112))))
   (Guard.join passCol 116 20 20
   (Guard.join passCol 116 8 12
   (Guard.join passCol 116 4 4
   groupCol116
   groupCol120)
   (Guard.join passCol 124 4 8
   groupCol124
   (Guard.join passCol 128 4 4
   groupCol128
   groupCol132)))
   (Guard.join passCol 136 8 12
   (Guard.join passCol 136 4 4
   groupCol136
   groupCol140)
   (Guard.join passCol 144 4 8
   groupCol144
   (Guard.join passCol 148 4 4
   groupCol148
   groupCol152))))))
   (Guard.join passCol 156 80 80
   (Guard.join passCol 156 40 40
   (Guard.join passCol 156 20 20
   (Guard.join passCol 156 8 12
   (Guard.join passCol 156 4 4
   groupCol156
   groupCol160)
   (Guard.join passCol 164 4 8
   groupCol164
   (Guard.join passCol 168 4 4
   groupCol168
   groupCol172)))
   (Guard.join passCol 176 8 12
   (Guard.join passCol 176 4 4
   groupCol176
   groupCol180)
   (Guard.join passCol 184 4 8
   groupCol184
   (Guard.join passCol 188 4 4
   groupCol188
   groupCol192))))
   (Guard.join passCol 196 20 20
   (Guard.join passCol 196 8 12
   (Guard.join passCol 196 4 4
   groupCol196
   groupCol200)
   (Guard.join passCol 204 4 8
   groupCol204
   (Guard.join passCol 208 4 4
   groupCol208
   groupCol212)))
   (Guard.join passCol 216 8 12
   (Guard.join passCol 216 4 4
   groupCol216
   groupCol220)
   (Guard.join passCol 224 4 8
   groupCol224
   (Guard.join passCol 228 4 4
   groupCol228
   groupCol232)))))
   (Guard.join passCol 236 40 40
   (Guard.join passCol 236 20 20
   (Guard.join passCol 236 8 12
   (Guard.join passCol 236 4 4
   groupCol236
   groupCol240)
   (Guard.join passCol 244 4 8
   groupCol244
   (Guard.join passCol 248 4 4
   groupCol248
   groupCol252)))
   (Guard.join passCol 256 8 12
   (Guard.join passCol 256 4 4
   groupCol256
   groupCol260)
   (Guard.join passCol 264 4 8
   groupCol264
   (Guard.join passCol 268 4 4
   groupCol268
   groupCol272))))
   (Guard.join passCol 276 20 20
   (Guard.join passCol 276 8 12
   (Guard.join passCol 276 4 4
   groupCol276
   groupCol280)
   (Guard.join passCol 284 4 8
   groupCol284
   (Guard.join passCol 288 4 4
   groupCol288
   groupCol292)))
   (Guard.join passCol 296 8 12
   (Guard.join passCol 296 4 4
   groupCol296
   groupCol300)
   (Guard.join passCol 304 4 8
   groupCol304
   (Guard.join passCol 308 4 4
   groupCol308
   groupCol312)))))))
   (Guard.join passCol 316 160 159
   (Guard.join passCol 316 80 80
   (Guard.join passCol 316 40 40
   (Guard.join passCol 316 20 20
   (Guard.join passCol 316 8 12
   (Guard.join passCol 316 4 4
   groupCol316
   groupCol320)
   (Guard.join passCol 324 4 8
   groupCol324
   (Guard.join passCol 328 4 4
   groupCol328
   groupCol332)))
   (Guard.join passCol 336 8 12
   (Guard.join passCol 336 4 4
   groupCol336
   groupCol340)
   (Guard.join passCol 344 4 8
   groupCol344
   (Guard.join passCol 348 4 4
   groupCol348
   groupCol352))))
   (Guard.join passCol 356 20 20
   (Guard.join passCol 356 8 12
   (Guard.join passCol 356 4 4
   groupCol356
   groupCol360)
   (Guard.join passCol 364 4 8
   groupCol364
   (Guard.join passCol 368 4 4
   groupCol368
   groupCol372)))
   (Guard.join passCol 376 8 12
   (Guard.join passCol 376 4 4
   groupCol376
   groupCol380)
   (Guard.join passCol 384 4 8
   groupCol384
   (Guard.join passCol 388 4 4
   groupCol388
   groupCol392)))))
   (Guard.join passCol 396 40 40
   (Guard.join passCol 396 20 20
   (Guard.join passCol 396 8 12
   (Guard.join passCol 396 4 4
   groupCol396
   groupCol400)
   (Guard.join passCol 404 4 8
   groupCol404
   (Guard.join passCol 408 4 4
   groupCol408
   groupCol412)))
   (Guard.join passCol 416 8 12
   (Guard.join passCol 416 4 4
   groupCol416
   groupCol420)
   (Guard.join passCol 424 4 8
   groupCol424
   (Guard.join passCol 428 4 4
   groupCol428
   groupCol432))))
   (Guard.join passCol 436 20 20
   (Guard.join passCol 436 8 12
   (Guard.join passCol 436 4 4
   groupCol436
   groupCol440)
   (Guard.join passCol 444 4 8
   groupCol444
   (Guard.join passCol 448 4 4
   groupCol448
   groupCol452)))
   (Guard.join passCol 456 8 12
   (Guard.join passCol 456 4 4
   groupCol456
   groupCol460)
   (Guard.join passCol 464 4 8
   groupCol464
   (Guard.join passCol 468 4 4
   groupCol468
   groupCol472))))))
   (Guard.join passCol 476 80 79
   (Guard.join passCol 476 40 40
   (Guard.join passCol 476 20 20
   (Guard.join passCol 476 8 12
   (Guard.join passCol 476 4 4
   groupCol476
   groupCol480)
   (Guard.join passCol 484 4 8
   groupCol484
   (Guard.join passCol 488 4 4
   groupCol488
   groupCol492)))
   (Guard.join passCol 496 8 12
   (Guard.join passCol 496 4 4
   groupCol496
   groupCol500)
   (Guard.join passCol 504 4 8
   groupCol504
   (Guard.join passCol 508 4 4
   groupCol508
   groupCol512))))
   (Guard.join passCol 516 20 20
   (Guard.join passCol 516 8 12
   (Guard.join passCol 516 4 4
   groupCol516
   groupCol520)
   (Guard.join passCol 524 4 8
   groupCol524
   (Guard.join passCol 528 4 4
   groupCol528
   groupCol532)))
   (Guard.join passCol 536 8 12
   (Guard.join passCol 536 4 4
   groupCol536
   groupCol540)
   (Guard.join passCol 544 4 8
   groupCol544
   (Guard.join passCol 548 4 4
   groupCol548
   groupCol552)))))
   (Guard.join passCol 556 40 39
   (Guard.join passCol 556 20 20
   (Guard.join passCol 556 8 12
   (Guard.join passCol 556 4 4
   groupCol556
   groupCol560)
   (Guard.join passCol 564 4 8
   groupCol564
   (Guard.join passCol 568 4 4
   groupCol568
   groupCol572)))
   (Guard.join passCol 576 8 12
   (Guard.join passCol 576 4 4
   groupCol576
   groupCol580)
   (Guard.join passCol 584 4 8
   groupCol584
   (Guard.join passCol 588 4 4
   groupCol588
   groupCol592))))
   (Guard.join passCol 596 20 19
   (Guard.join passCol 596 8 12
   (Guard.join passCol 596 4 4
   groupCol596
   groupCol600)
   (Guard.join passCol 604 4 8
   groupCol604
   (Guard.join passCol 608 4 4
   groupCol608
   groupCol612)))
   (Guard.join passCol 616 8 11
   (Guard.join passCol 616 4 4
   groupCol616
   groupCol620)
   (Guard.join passCol 624 4 7
   groupCol624
   (Guard.join passCol 628 4 3
   groupCol628
   groupCol632))))))))

end Theory.KitaevCut.Inset.Machine.StrictStorage
