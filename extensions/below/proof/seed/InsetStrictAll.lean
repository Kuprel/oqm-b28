import InsetGuardJoin
import InsetGuardTests
import InsetStrictBatch0000
import InsetStrictBatch0032
import InsetStrictBatch0064
import InsetStrictBatch0096
import InsetStrictBatch0128
import InsetStrictBatch0160
import InsetStrictBatch0192
import InsetStrictBatch0224
import InsetStrictBatch0256
import InsetStrictBatch0288
import InsetStrictBatch0320
import InsetStrictBatch0352
import InsetStrictBatch0384
import InsetStrictBatch0416
import InsetStrictBatch0448
import InsetStrictBatch0480
import InsetStrictBatch0512
import InsetStrictBatch0544
import InsetStrictBatch0576
import InsetStrictBatch0608

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace Theory.KitaevCut.Inset.Machine.Guard.Strict

theorem allRows : ∀ i < 635, validRow i = true :=
  complete validRow 635 (join validRow 0 316 319
    (join validRow 0 156 160
      (join validRow 0 76 80
        (join validRow 0 36 40
          (join validRow 0 16 20
            (join validRow 0 8 8
              (join validRow 0 4 4
                (group0)
                (group4))
              (join validRow 8 4 4
                (group8)
                (group12)))
            (join validRow 16 8 12
              (join validRow 16 4 4
                (group16)
                (group20))
              (join validRow 24 4 8
                (group24)
                (join validRow 28 4 4
                  (group28)
                  (group32)))))
          (join validRow 36 20 20
            (join validRow 36 8 12
              (join validRow 36 4 4
                (group36)
                (group40))
              (join validRow 44 4 8
                (group44)
                (join validRow 48 4 4
                  (group48)
                  (group52))))
            (join validRow 56 8 12
              (join validRow 56 4 4
                (group56)
                (group60))
              (join validRow 64 4 8
                (group64)
                (join validRow 68 4 4
                  (group68)
                  (group72))))))
        (join validRow 76 40 40
          (join validRow 76 20 20
            (join validRow 76 8 12
              (join validRow 76 4 4
                (group76)
                (group80))
              (join validRow 84 4 8
                (group84)
                (join validRow 88 4 4
                  (group88)
                  (group92))))
            (join validRow 96 8 12
              (join validRow 96 4 4
                (group96)
                (group100))
              (join validRow 104 4 8
                (group104)
                (join validRow 108 4 4
                  (group108)
                  (group112)))))
          (join validRow 116 20 20
            (join validRow 116 8 12
              (join validRow 116 4 4
                (group116)
                (group120))
              (join validRow 124 4 8
                (group124)
                (join validRow 128 4 4
                  (group128)
                  (group132))))
            (join validRow 136 8 12
              (join validRow 136 4 4
                (group136)
                (group140))
              (join validRow 144 4 8
                (group144)
                (join validRow 148 4 4
                  (group148)
                  (group152)))))))
      (join validRow 156 80 80
        (join validRow 156 40 40
          (join validRow 156 20 20
            (join validRow 156 8 12
              (join validRow 156 4 4
                (group156)
                (group160))
              (join validRow 164 4 8
                (group164)
                (join validRow 168 4 4
                  (group168)
                  (group172))))
            (join validRow 176 8 12
              (join validRow 176 4 4
                (group176)
                (group180))
              (join validRow 184 4 8
                (group184)
                (join validRow 188 4 4
                  (group188)
                  (group192)))))
          (join validRow 196 20 20
            (join validRow 196 8 12
              (join validRow 196 4 4
                (group196)
                (group200))
              (join validRow 204 4 8
                (group204)
                (join validRow 208 4 4
                  (group208)
                  (group212))))
            (join validRow 216 8 12
              (join validRow 216 4 4
                (group216)
                (group220))
              (join validRow 224 4 8
                (group224)
                (join validRow 228 4 4
                  (group228)
                  (group232))))))
        (join validRow 236 40 40
          (join validRow 236 20 20
            (join validRow 236 8 12
              (join validRow 236 4 4
                (group236)
                (group240))
              (join validRow 244 4 8
                (group244)
                (join validRow 248 4 4
                  (group248)
                  (group252))))
            (join validRow 256 8 12
              (join validRow 256 4 4
                (group256)
                (group260))
              (join validRow 264 4 8
                (group264)
                (join validRow 268 4 4
                  (group268)
                  (group272)))))
          (join validRow 276 20 20
            (join validRow 276 8 12
              (join validRow 276 4 4
                (group276)
                (group280))
              (join validRow 284 4 8
                (group284)
                (join validRow 288 4 4
                  (group288)
                  (group292))))
            (join validRow 296 8 12
              (join validRow 296 4 4
                (group296)
                (group300))
              (join validRow 304 4 8
                (group304)
                (join validRow 308 4 4
                  (group308)
                  (group312))))))))
    (join validRow 316 160 159
      (join validRow 316 80 80
        (join validRow 316 40 40
          (join validRow 316 20 20
            (join validRow 316 8 12
              (join validRow 316 4 4
                (group316)
                (group320))
              (join validRow 324 4 8
                (group324)
                (join validRow 328 4 4
                  (group328)
                  (group332))))
            (join validRow 336 8 12
              (join validRow 336 4 4
                (group336)
                (group340))
              (join validRow 344 4 8
                (group344)
                (join validRow 348 4 4
                  (group348)
                  (group352)))))
          (join validRow 356 20 20
            (join validRow 356 8 12
              (join validRow 356 4 4
                (group356)
                (group360))
              (join validRow 364 4 8
                (group364)
                (join validRow 368 4 4
                  (group368)
                  (group372))))
            (join validRow 376 8 12
              (join validRow 376 4 4
                (group376)
                (group380))
              (join validRow 384 4 8
                (group384)
                (join validRow 388 4 4
                  (group388)
                  (group392))))))
        (join validRow 396 40 40
          (join validRow 396 20 20
            (join validRow 396 8 12
              (join validRow 396 4 4
                (group396)
                (group400))
              (join validRow 404 4 8
                (group404)
                (join validRow 408 4 4
                  (group408)
                  (group412))))
            (join validRow 416 8 12
              (join validRow 416 4 4
                (group416)
                (group420))
              (join validRow 424 4 8
                (group424)
                (join validRow 428 4 4
                  (group428)
                  (group432)))))
          (join validRow 436 20 20
            (join validRow 436 8 12
              (join validRow 436 4 4
                (group436)
                (group440))
              (join validRow 444 4 8
                (group444)
                (join validRow 448 4 4
                  (group448)
                  (group452))))
            (join validRow 456 8 12
              (join validRow 456 4 4
                (group456)
                (group460))
              (join validRow 464 4 8
                (group464)
                (join validRow 468 4 4
                  (group468)
                  (group472)))))))
      (join validRow 476 80 79
        (join validRow 476 40 40
          (join validRow 476 20 20
            (join validRow 476 8 12
              (join validRow 476 4 4
                (group476)
                (group480))
              (join validRow 484 4 8
                (group484)
                (join validRow 488 4 4
                  (group488)
                  (group492))))
            (join validRow 496 8 12
              (join validRow 496 4 4
                (group496)
                (group500))
              (join validRow 504 4 8
                (group504)
                (join validRow 508 4 4
                  (group508)
                  (group512)))))
          (join validRow 516 20 20
            (join validRow 516 8 12
              (join validRow 516 4 4
                (group516)
                (group520))
              (join validRow 524 4 8
                (group524)
                (join validRow 528 4 4
                  (group528)
                  (group532))))
            (join validRow 536 8 12
              (join validRow 536 4 4
                (group536)
                (group540))
              (join validRow 544 4 8
                (group544)
                (join validRow 548 4 4
                  (group548)
                  (group552))))))
        (join validRow 556 40 39
          (join validRow 556 20 20
            (join validRow 556 8 12
              (join validRow 556 4 4
                (group556)
                (group560))
              (join validRow 564 4 8
                (group564)
                (join validRow 568 4 4
                  (group568)
                  (group572))))
            (join validRow 576 8 12
              (join validRow 576 4 4
                (group576)
                (group580))
              (join validRow 584 4 8
                (group584)
                (join validRow 588 4 4
                  (group588)
                  (group592)))))
          (join validRow 596 20 19
            (join validRow 596 8 12
              (join validRow 596 4 4
                (group596)
                (group600))
              (join validRow 604 4 8
                (group604)
                (join validRow 608 4 4
                  (group608)
                  (group612))))
            (join validRow 616 8 11
              (join validRow 616 4 4
                (group616)
                (group620))
              (join validRow 624 4 7
                (group624)
                (join validRow 628 4 3
                  (group628)
                  (group632)))))))))

theorem accepted : Accepted Dyadic.strictData 635 proposal :=
  ⟨by decide,by decide,allRows⟩

end Theory.KitaevCut.Inset.Machine.Guard.Strict
