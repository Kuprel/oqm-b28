import InsetStrictStoreAux0000
import InsetStrictStoreAux0128
import InsetStrictStoreAux0256
import InsetStrictStoreAux0384
import InsetStrictStoreAux0512

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

namespace Theory.KitaevCut.Inset.Machine.StrictStorage

theorem allAux : ∀ i < 635, passAux i = true :=
  Guard.complete passAux 635 (Guard.join passAux 0 320 315
   (Guard.join passAux 0 160 160
   (Guard.join passAux 0 80 80
   (Guard.join passAux 0 40 40
   (Guard.join passAux 0 16 24
   (Guard.join passAux 0 8 8
   groupAux0
   groupAux8)
   (Guard.join passAux 16 8 16
   groupAux16
   (Guard.join passAux 24 8 8
   groupAux24
   groupAux32)))
   (Guard.join passAux 40 16 24
   (Guard.join passAux 40 8 8
   groupAux40
   groupAux48)
   (Guard.join passAux 56 8 16
   groupAux56
   (Guard.join passAux 64 8 8
   groupAux64
   groupAux72))))
   (Guard.join passAux 80 40 40
   (Guard.join passAux 80 16 24
   (Guard.join passAux 80 8 8
   groupAux80
   groupAux88)
   (Guard.join passAux 96 8 16
   groupAux96
   (Guard.join passAux 104 8 8
   groupAux104
   groupAux112)))
   (Guard.join passAux 120 16 24
   (Guard.join passAux 120 8 8
   groupAux120
   groupAux128)
   (Guard.join passAux 136 8 16
   groupAux136
   (Guard.join passAux 144 8 8
   groupAux144
   groupAux152)))))
   (Guard.join passAux 160 80 80
   (Guard.join passAux 160 40 40
   (Guard.join passAux 160 16 24
   (Guard.join passAux 160 8 8
   groupAux160
   groupAux168)
   (Guard.join passAux 176 8 16
   groupAux176
   (Guard.join passAux 184 8 8
   groupAux184
   groupAux192)))
   (Guard.join passAux 200 16 24
   (Guard.join passAux 200 8 8
   groupAux200
   groupAux208)
   (Guard.join passAux 216 8 16
   groupAux216
   (Guard.join passAux 224 8 8
   groupAux224
   groupAux232))))
   (Guard.join passAux 240 40 40
   (Guard.join passAux 240 16 24
   (Guard.join passAux 240 8 8
   groupAux240
   groupAux248)
   (Guard.join passAux 256 8 16
   groupAux256
   (Guard.join passAux 264 8 8
   groupAux264
   groupAux272)))
   (Guard.join passAux 280 16 24
   (Guard.join passAux 280 8 8
   groupAux280
   groupAux288)
   (Guard.join passAux 296 8 16
   groupAux296
   (Guard.join passAux 304 8 8
   groupAux304
   groupAux312))))))
   (Guard.join passAux 320 160 155
   (Guard.join passAux 320 80 80
   (Guard.join passAux 320 40 40
   (Guard.join passAux 320 16 24
   (Guard.join passAux 320 8 8
   groupAux320
   groupAux328)
   (Guard.join passAux 336 8 16
   groupAux336
   (Guard.join passAux 344 8 8
   groupAux344
   groupAux352)))
   (Guard.join passAux 360 16 24
   (Guard.join passAux 360 8 8
   groupAux360
   groupAux368)
   (Guard.join passAux 376 8 16
   groupAux376
   (Guard.join passAux 384 8 8
   groupAux384
   groupAux392))))
   (Guard.join passAux 400 40 40
   (Guard.join passAux 400 16 24
   (Guard.join passAux 400 8 8
   groupAux400
   groupAux408)
   (Guard.join passAux 416 8 16
   groupAux416
   (Guard.join passAux 424 8 8
   groupAux424
   groupAux432)))
   (Guard.join passAux 440 16 24
   (Guard.join passAux 440 8 8
   groupAux440
   groupAux448)
   (Guard.join passAux 456 8 16
   groupAux456
   (Guard.join passAux 464 8 8
   groupAux464
   groupAux472)))))
   (Guard.join passAux 480 80 75
   (Guard.join passAux 480 40 40
   (Guard.join passAux 480 16 24
   (Guard.join passAux 480 8 8
   groupAux480
   groupAux488)
   (Guard.join passAux 496 8 16
   groupAux496
   (Guard.join passAux 504 8 8
   groupAux504
   groupAux512)))
   (Guard.join passAux 520 16 24
   (Guard.join passAux 520 8 8
   groupAux520
   groupAux528)
   (Guard.join passAux 536 8 16
   groupAux536
   (Guard.join passAux 544 8 8
   groupAux544
   groupAux552))))
   (Guard.join passAux 560 40 35
   (Guard.join passAux 560 16 24
   (Guard.join passAux 560 8 8
   groupAux560
   groupAux568)
   (Guard.join passAux 576 8 16
   groupAux576
   (Guard.join passAux 584 8 8
   groupAux584
   groupAux592)))
   (Guard.join passAux 600 16 19
   (Guard.join passAux 600 8 8
   groupAux600
   groupAux608)
   (Guard.join passAux 616 8 11
   groupAux616
   (Guard.join passAux 624 8 3
   groupAux624
   groupAux632)))))))

end Theory.KitaevCut.Inset.Machine.StrictStorage
