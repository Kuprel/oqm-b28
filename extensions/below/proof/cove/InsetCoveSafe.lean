import InsetCoveSquare

/-!
# The strict comparison on the free coordinates
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor Ends Ends.Line
open Ends.Line.Rim
open Guard (Rows)
noncomputable section
namespace Cove
variable {I : Type} [Fintype I] [DecidableEq I] {p : Frame I}
    {v : Cove} {M : Board} {P Q G H : Rows} {X : Matrix I I ℝ}

theorem secure_form (B : Matrix I I ℝ) (hn : Fintype.card I ≤ 1024)
    (h : Box (Line.reflect X - (1/2^30:ℝ) • (1 : Matrix I I ℝ) - Bᵀ*B)
      (1/2^49 + 1/2^180)) :
    (Line.reflect X - (1/2^40:ℝ) • (1 : Matrix I I ℝ)).PosSemidef := by
  have hb : (Bᵀ * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have hf : (Bᵀ*B)ᵀ = Bᵀ*B := by rw [transpose_mul,transpose_transpose]
  have hx : (Line.reflect X)ᵀ = Line.reflect X := by
    rw [Line.reflect,transpose_smul,transpose_add,transpose_transpose,add_comm]
  have hs : (Line.reflect X - (1/2^40:ℝ) • (1 : Matrix I I ℝ) - Bᵀ*B)ᵀ =
      Line.reflect X - (1/2^40:ℝ) • (1 : Matrix I I ℝ) - Bᵀ*B := by
    rw [transpose_sub,hf,transpose_sub,hx,transpose_smul,transpose_one]
  have hc : (1/2^49+1/2^180:ℝ)*Fintype.card I < 1/2^30-1/2^40 := by
    have he : (Fintype.card I:ℝ) ≤ 1024 := by exact_mod_cast hn
    linarith only [he]
  have hh : Line.reflect X - (1/2^40:ℝ) • (1 : Matrix I I ℝ) - Bᵀ*B -
      (1/2^30-1/2^40:ℝ) • 1 = Line.reflect X - (1/2^30:ℝ) • 1 - Bᵀ*B := by
    rw [sub_smul]
    abel
  rw [← hh] at h
  simpa only [sub_add_cancel] using ((h.strict hs (by positivity) hc).posSemidef.add hb)

theorem Checked.safe (h : v.Checked p.n M P Q G H) (hn : p.n ≤ 1024)
    (ha : Near p p (table p.n M P Q G H) scale X (1/2^49)) :
    (Line.reflect X - (1/2^40:ℝ) • (1 : Matrix I I ℝ)).PosSemidef := by
  have hr := h.read
  simp only [Cove.read,Bool.and_eq_true] at hr
  have ht := adjusted (v := v) (ha.copy h.cap (fun i hi => (hr i hi).2))
  have hu := h.factor_near hn ht.fits
  apply secure_form (v.factor p) (p.card.le.trans hn)
  simpa only [sub_add_sub_cancel] using ht.close.plus hu.close.reverse

omit [DecidableEq I] in
theorem contribution_near {Y : Matrix I I ℝ}
    (hp : Near p p (slab p.n P) scale X (1/2^185))
    (hg : Near p p (slab p.n G) scale Y (1/2^51)) :
    Near p p (contribution p.n P G) scale ((2:ℝ) • X - Y) (1/2^51 + 2*(1/2^185)) := by
  have hh := (hp.mult 2).sub hg
  rw [Int.cast_ofNat] at hh
  exact hh.widen (by norm_num)

theorem Checked.join {Y Z : Matrix I I ℝ}
    (h : v.Checked p.n M P Q G H) (hn : p.n ≤ 1024)
    (hm : Near p p M scale X (1/2^77))
    (hl : Near p p (contribution p.n P G) scale Y (1/2^51 + 2*(1/2^185)))
    (hr : Near p p (contribution p.n Q H) scale Z (1/2^51 + 2*(1/2^185))) :
    (Line.reflect (X + Y + Z) - (1/2^40:ℝ) • (1 : Matrix I I ℝ)).PosSemidef :=
  h.safe hn (((hm.add hl).add hr).widen (by norm_num))

end Cove
end
end Theory.KitaevCut.Inset.Machine.Iron
