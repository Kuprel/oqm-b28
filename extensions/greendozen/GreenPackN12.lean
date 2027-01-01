import GreenPackSeed12

/-!
# Packed verification at 12 sites
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 4000000000

theorem band12_0 : batch (work 9 171 1056 2120 rows12) 0 4 = true := by
  decide +kernel

theorem band12_4 : batch (work 9 171 1056 2120 rows12) 4 8 = true := by
  decide +kernel

theorem band12_8 : batch (work 9 171 1056 2120 rows12) 8 12 = true := by
  decide +kernel

theorem band12_12 : batch (work 9 171 1056 2120 rows12) 12 16 = true := by
  decide +kernel

theorem band12_16 : batch (work 9 171 1056 2120 rows12) 16 20 = true := by
  decide +kernel

theorem band12_20 : batch (work 9 171 1056 2120 rows12) 20 24 = true := by
  decide +kernel

theorem band12_24 : batch (work 9 171 1056 2120 rows12) 24 28 = true := by
  decide +kernel

theorem band12_28 : batch (work 9 171 1056 2120 rows12) 28 32 = true := by
  decide +kernel

theorem band12_32 : batch (work 9 171 1056 2120 rows12) 32 36 = true := by
  decide +kernel

theorem band12_36 : batch (work 9 171 1056 2120 rows12) 36 40 = true := by
  decide +kernel

theorem band12_40 : batch (work 9 171 1056 2120 rows12) 40 44 = true := by
  decide +kernel

theorem band12_44 : batch (work 9 171 1056 2120 rows12) 44 48 = true := by
  decide +kernel

theorem band12_48 : batch (work 9 171 1056 2120 rows12) 48 52 = true := by
  decide +kernel

theorem band12_52 : batch (work 9 171 1056 2120 rows12) 52 56 = true := by
  decide +kernel

theorem band12_56 : batch (work 9 171 1056 2120 rows12) 56 60 = true := by
  decide +kernel

theorem band12_60 : batch (work 9 171 1056 2120 rows12) 60 64 = true := by
  decide +kernel

theorem band12_64 : batch (work 9 171 1056 2120 rows12) 64 68 = true := by
  decide +kernel

theorem band12_68 : batch (work 9 171 1056 2120 rows12) 68 72 = true := by
  decide +kernel

theorem band12_72 : batch (work 9 171 1056 2120 rows12) 72 76 = true := by
  decide +kernel

theorem band12_76 : batch (work 9 171 1056 2120 rows12) 76 80 = true := by
  decide +kernel

theorem band12_80 : batch (work 9 171 1056 2120 rows12) 80 84 = true := by
  decide +kernel

theorem band12_84 : batch (work 9 171 1056 2120 rows12) 84 88 = true := by
  decide +kernel

theorem band12_88 : batch (work 9 171 1056 2120 rows12) 88 92 = true := by
  decide +kernel

theorem band12_92 : batch (work 9 171 1056 2120 rows12) 92 96 = true := by
  decide +kernel

theorem band12_96 : batch (work 9 171 1056 2120 rows12) 96 100 = true := by
  decide +kernel

theorem band12_100 : batch (work 9 171 1056 2120 rows12) 100 104 = true := by
  decide +kernel

theorem band12_104 : batch (work 9 171 1056 2120 rows12) 104 108 = true := by
  decide +kernel

theorem band12_108 : batch (work 9 171 1056 2120 rows12) 108 112 = true := by
  decide +kernel

theorem band12_112 : batch (work 9 171 1056 2120 rows12) 112 116 = true := by
  decide +kernel

theorem band12_116 : batch (work 9 171 1056 2120 rows12) 116 120 = true := by
  decide +kernel

theorem band12_120 : batch (work 9 171 1056 2120 rows12) 120 124 = true := by
  decide +kernel

theorem band12_124 : batch (work 9 171 1056 2120 rows12) 124 128 = true := by
  decide +kernel

theorem band12_128 : batch (work 9 171 1056 2120 rows12) 128 132 = true := by
  decide +kernel

theorem band12_132 : batch (work 9 171 1056 2120 rows12) 132 136 = true := by
  decide +kernel

theorem band12_136 : batch (work 9 171 1056 2120 rows12) 136 140 = true := by
  decide +kernel

theorem band12_140 : batch (work 9 171 1056 2120 rows12) 140 144 = true := by
  decide +kernel

theorem band12_144 : batch (work 9 171 1056 2120 rows12) 144 148 = true := by
  decide +kernel

theorem band12_148 : batch (work 9 171 1056 2120 rows12) 148 152 = true := by
  decide +kernel

theorem band12_152 : batch (work 9 171 1056 2120 rows12) 152 156 = true := by
  decide +kernel

theorem band12_156 : batch (work 9 171 1056 2120 rows12) 156 160 = true := by
  decide +kernel

theorem band12_160 : batch (work 9 171 1056 2120 rows12) 160 164 = true := by
  decide +kernel

theorem band12_164 : batch (work 9 171 1056 2120 rows12) 164 168 = true := by
  decide +kernel

theorem band12_168 : batch (work 9 171 1056 2120 rows12) 168 172 = true := by
  decide +kernel

theorem band12_172 : batch (work 9 171 1056 2120 rows12) 172 176 = true := by
  decide +kernel

theorem band12_176 : batch (work 9 171 1056 2120 rows12) 176 180 = true := by
  decide +kernel

theorem band12_180 : batch (work 9 171 1056 2120 rows12) 180 184 = true := by
  decide +kernel

theorem band12_184 : batch (work 9 171 1056 2120 rows12) 184 188 = true := by
  decide +kernel

theorem band12_188 : batch (work 9 171 1056 2120 rows12) 188 192 = true := by
  decide +kernel

theorem band12_192 : batch (work 9 171 1056 2120 rows12) 192 196 = true := by
  decide +kernel

theorem band12_196 : batch (work 9 171 1056 2120 rows12) 196 200 = true := by
  decide +kernel

theorem band12_200 : batch (work 9 171 1056 2120 rows12) 200 204 = true := by
  decide +kernel

theorem band12_204 : batch (work 9 171 1056 2120 rows12) 204 208 = true := by
  decide +kernel

theorem band12_208 : batch (work 9 171 1056 2120 rows12) 208 212 = true := by
  decide +kernel

theorem band12_212 : batch (work 9 171 1056 2120 rows12) 212 216 = true := by
  decide +kernel

theorem band12_216 : batch (work 9 171 1056 2120 rows12) 216 220 = true := by
  decide +kernel

theorem band12_220 : batch (work 9 171 1056 2120 rows12) 220 224 = true := by
  decide +kernel

theorem band12_224 : batch (work 9 171 1056 2120 rows12) 224 228 = true := by
  decide +kernel

theorem band12_228 : batch (work 9 171 1056 2120 rows12) 228 232 = true := by
  decide +kernel

theorem band12_232 : batch (work 9 171 1056 2120 rows12) 232 236 = true := by
  decide +kernel

theorem band12_236 : batch (work 9 171 1056 2120 rows12) 236 240 = true := by
  decide +kernel

theorem band12_240 : batch (work 9 171 1056 2120 rows12) 240 244 = true := by
  decide +kernel

theorem band12_244 : batch (work 9 171 1056 2120 rows12) 244 248 = true := by
  decide +kernel

theorem band12_248 : batch (work 9 171 1056 2120 rows12) 248 252 = true := by
  decide +kernel

theorem band12_252 : batch (work 9 171 1056 2120 rows12) 252 256 = true := by
  decide +kernel

theorem band12_256 : batch (work 9 171 1056 2120 rows12) 256 260 = true := by
  decide +kernel

theorem band12_260 : batch (work 9 171 1056 2120 rows12) 260 264 = true := by
  decide +kernel

theorem band12_264 : batch (work 9 171 1056 2120 rows12) 264 268 = true := by
  decide +kernel

theorem band12_268 : batch (work 9 171 1056 2120 rows12) 268 272 = true := by
  decide +kernel

theorem band12_272 : batch (work 9 171 1056 2120 rows12) 272 276 = true := by
  decide +kernel

theorem band12_276 : batch (work 9 171 1056 2120 rows12) 276 280 = true := by
  decide +kernel

theorem band12_280 : batch (work 9 171 1056 2120 rows12) 280 284 = true := by
  decide +kernel

theorem band12_284 : batch (work 9 171 1056 2120 rows12) 284 288 = true := by
  decide +kernel

theorem band12_288 : batch (work 9 171 1056 2120 rows12) 288 292 = true := by
  decide +kernel

theorem band12_292 : batch (work 9 171 1056 2120 rows12) 292 296 = true := by
  decide +kernel

theorem band12_296 : batch (work 9 171 1056 2120 rows12) 296 300 = true := by
  decide +kernel

theorem band12_300 : batch (work 9 171 1056 2120 rows12) 300 304 = true := by
  decide +kernel

theorem band12_304 : batch (work 9 171 1056 2120 rows12) 304 308 = true := by
  decide +kernel

theorem band12_308 : batch (work 9 171 1056 2120 rows12) 308 312 = true := by
  decide +kernel

theorem band12_312 : batch (work 9 171 1056 2120 rows12) 312 316 = true := by
  decide +kernel

theorem band12_316 : batch (work 9 171 1056 2120 rows12) 316 320 = true := by
  decide +kernel

theorem band12_320 : batch (work 9 171 1056 2120 rows12) 320 324 = true := by
  decide +kernel

theorem band12_324 : batch (work 9 171 1056 2120 rows12) 324 328 = true := by
  decide +kernel

theorem band12_328 : batch (work 9 171 1056 2120 rows12) 328 332 = true := by
  decide +kernel

theorem band12_332 : batch (work 9 171 1056 2120 rows12) 332 336 = true := by
  decide +kernel

theorem band12_336 : batch (work 9 171 1056 2120 rows12) 336 340 = true := by
  decide +kernel

theorem band12_340 : batch (work 9 171 1056 2120 rows12) 340 344 = true := by
  decide +kernel

theorem band12_344 : batch (work 9 171 1056 2120 rows12) 344 345 = true := by
  decide +kernel

theorem valid12 : GreenRows.Valid 9 :=
  success pass12
    (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join band12_0 band12_4) band12_8) band12_12) band12_16) band12_20) band12_24) band12_28) band12_32) band12_36) band12_40) band12_44) band12_48) band12_52) band12_56) band12_60) band12_64) band12_68) band12_72) band12_76) band12_80) band12_84) band12_88) band12_92) band12_96) band12_100) band12_104) band12_108) band12_112) band12_116) band12_120) band12_124) band12_128) band12_132) band12_136) band12_140) band12_144) band12_148) band12_152) band12_156) band12_160) band12_164) band12_168) band12_172) band12_176) band12_180) band12_184) band12_188) band12_192) band12_196) band12_200) band12_204) band12_208) band12_212) band12_216) band12_220) band12_224) band12_228) band12_232) band12_236) band12_240) band12_244) band12_248) band12_252) band12_256) band12_260) band12_264) band12_268) band12_272) band12_276) band12_280) band12_284) band12_288) band12_292) band12_296) band12_300) band12_304) band12_308) band12_312) band12_316) band12_320) band12_324) band12_328) band12_332) band12_336) band12_340) band12_344)

end
end Theory.KitaevPauli.Ring.GreenPack
