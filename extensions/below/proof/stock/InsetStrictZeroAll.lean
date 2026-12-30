import InsetStrictZeroBatch0000
import InsetStrictZeroBatch0128
import InsetStrictZeroBatch0256
import InsetStrictZeroBatch0384
import InsetStrictZeroBatch0512

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.Inset.Machine.StrictRun
open Guard

theorem full : ∀ i < 635, pass i = true :=
  complete pass 635 (Guard.join pass 0 320 315
    (Guard.join pass 0 160 160
    (Guard.join pass 0 80 80
    (Guard.join pass 0 40 40
    (Guard.join pass 0 16 24
    (Guard.join pass 0 8 8
    group0
    group8)
    (Guard.join pass 16 8 16
    group16
    (Guard.join pass 24 8 8
    group24
    group32)))
    (Guard.join pass 40 16 24
    (Guard.join pass 40 8 8
    group40
    group48)
    (Guard.join pass 56 8 16
    group56
    (Guard.join pass 64 8 8
    group64
    group72))))
    (Guard.join pass 80 40 40
    (Guard.join pass 80 16 24
    (Guard.join pass 80 8 8
    group80
    group88)
    (Guard.join pass 96 8 16
    group96
    (Guard.join pass 104 8 8
    group104
    group112)))
    (Guard.join pass 120 16 24
    (Guard.join pass 120 8 8
    group120
    group128)
    (Guard.join pass 136 8 16
    group136
    (Guard.join pass 144 8 8
    group144
    group152)))))
    (Guard.join pass 160 80 80
    (Guard.join pass 160 40 40
    (Guard.join pass 160 16 24
    (Guard.join pass 160 8 8
    group160
    group168)
    (Guard.join pass 176 8 16
    group176
    (Guard.join pass 184 8 8
    group184
    group192)))
    (Guard.join pass 200 16 24
    (Guard.join pass 200 8 8
    group200
    group208)
    (Guard.join pass 216 8 16
    group216
    (Guard.join pass 224 8 8
    group224
    group232))))
    (Guard.join pass 240 40 40
    (Guard.join pass 240 16 24
    (Guard.join pass 240 8 8
    group240
    group248)
    (Guard.join pass 256 8 16
    group256
    (Guard.join pass 264 8 8
    group264
    group272)))
    (Guard.join pass 280 16 24
    (Guard.join pass 280 8 8
    group280
    group288)
    (Guard.join pass 296 8 16
    group296
    (Guard.join pass 304 8 8
    group304
    group312))))))
    (Guard.join pass 320 160 155
    (Guard.join pass 320 80 80
    (Guard.join pass 320 40 40
    (Guard.join pass 320 16 24
    (Guard.join pass 320 8 8
    group320
    group328)
    (Guard.join pass 336 8 16
    group336
    (Guard.join pass 344 8 8
    group344
    group352)))
    (Guard.join pass 360 16 24
    (Guard.join pass 360 8 8
    group360
    group368)
    (Guard.join pass 376 8 16
    group376
    (Guard.join pass 384 8 8
    group384
    group392))))
    (Guard.join pass 400 40 40
    (Guard.join pass 400 16 24
    (Guard.join pass 400 8 8
    group400
    group408)
    (Guard.join pass 416 8 16
    group416
    (Guard.join pass 424 8 8
    group424
    group432)))
    (Guard.join pass 440 16 24
    (Guard.join pass 440 8 8
    group440
    group448)
    (Guard.join pass 456 8 16
    group456
    (Guard.join pass 464 8 8
    group464
    group472)))))
    (Guard.join pass 480 80 75
    (Guard.join pass 480 40 40
    (Guard.join pass 480 16 24
    (Guard.join pass 480 8 8
    group480
    group488)
    (Guard.join pass 496 8 16
    group496
    (Guard.join pass 504 8 8
    group504
    group512)))
    (Guard.join pass 520 16 24
    (Guard.join pass 520 8 8
    group520
    group528)
    (Guard.join pass 536 8 16
    group536
    (Guard.join pass 544 8 8
    group544
    group552))))
    (Guard.join pass 560 40 35
    (Guard.join pass 560 16 24
    (Guard.join pass 560 8 8
    group560
    group568)
    (Guard.join pass 576 8 16
    group576
    (Guard.join pass 584 8 8
    group584
    group592)))
    (Guard.join pass 600 16 19
    (Guard.join pass 600 8 8
    group600
    group608)
    (Guard.join pass 616 8 11
    group616
    (Guard.join pass 624 8 3
    group624
    group632)))))))

theorem checked : Checked Dyadic.strictData 635 proposed :=
  ⟨exact_mass,large,full⟩

end Theory.KitaevCut.Inset.Machine.StrictRun
