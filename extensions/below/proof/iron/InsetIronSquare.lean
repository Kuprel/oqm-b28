import InsetIronRound

/-!
# A certified positive margin

The supplied square factor leaves a diagonal of size 2⁻⁴⁸. One half
of this diagonal absorbs all errors, including the difference between
the exact form and the supplied data. The other half is available
for bounding perturbations in a later calculation.
-/
set_option maxRecDepth 20000
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Minor
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : Frame I}
    {A C : Board} {X : Matrix I I ℝ} {d : ℝ}

def Safely (X : Matrix I I ℝ) := (X - guardRate • (1 : Matrix I I ℝ)).PosSemidef

omit [Fintype I] in
theorem Safely.psd (h : Safely X) : X.PosSemidef := by
  have ht := Matrix.PosSemidef.one (n := I) (R := ℝ)
  have hs := ht.smul (show 0 ≤ guardRate from by unfold guardRate; positivity)
  simpa only [sub_add_cancel] using Matrix.PosSemidef.add h hs

theorem secure (hn : Fintype.card I ≤ 4096) (hx : Xᵀ = X) (B : Matrix I I ℝ)
    (h : Box ((X-Bᵀ*B)-(2*guardRate) • (1 : Matrix I I ℝ)) (1/2^63)) :
    Safely X := by
  have hb : (Bᵀ * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have hf : (Bᵀ*B)ᵀ = Bᵀ*B := by rw [transpose_mul,transpose_transpose]
  have hs : (X-guardRate • (1 : Matrix I I ℝ)-Bᵀ*B)ᵀ = X-guardRate • (1 : Matrix I I ℝ)-Bᵀ*B := by
    rw [transpose_sub,hf,transpose_sub,hx,transpose_smul,transpose_one]
  have hc : (1/2^63:ℝ) * Fintype.card I < guardRate := by
    have he : (Fintype.card I:ℝ) ≤ 4096 := by exact_mod_cast hn
    unfold guardRate
    linarith only [he]
  have hh : X-guardRate • (1 : Matrix I I ℝ)-Bᵀ*B-guardRate • 1 =
      X-Bᵀ*B-(2*guardRate) • (1 : Matrix I I ℝ) := by
    rw [two_mul,add_smul]
    abel
  rw [← hh] at h
  simpa only [Safely,sub_add_cancel] using ((h.strict hs (by positivity) hc).posSemidef.add hb)

theorem from_factor (ha : Near p p A scale X d) (hc : Board.Fits p.n p.n C)
    (hn : p.n ≤ 4096) (hs : Xᵀ = X) (hd : d ≤ 1/2^64)
    (hb : 4*(p.n*C.cap*C.cap+scale*(A.cap+gap)) ≤ radix)
    (h : ∀ i < p.n, squareRow p.n A C i = true) : Safely X := by
  have he := agree_bound (p := p) (q := p) (hc.t_times hc)
    (ha.fits.minus (diag_fit p.n gap))
    (by simpa only [Board.tProd,Board.mix,Board.sub,diag,Int.natAbs_natCast] using hb) h
  rw [Board.t_product,sub_mat,diag_mat] at he
  have hgap : ((↑gap:ℤ):ℝ)/scale = 2*guardRate := by
    norm_num [gap,scale,guardRate]
  rw [hgap] at he
  apply secure (p.card.le.trans hn) hs (C.mat p p scale)
  have hh := ha.close.plus he.reverse
  have hm : d+residue ≤ 1/2^63 := by unfold residue; linarith only [hd]
  have H := hh.weaken hm
  rw [show X - A.mat p p scale +
    (A.mat p p scale - (2*guardRate) • (1 : Matrix I I ℝ) -
      (C.mat p p scale)ᵀ * C.mat p p scale) =
    X - (C.mat p p scale)ᵀ * C.mat p p scale -
      (2*guardRate) • (1 : Matrix I I ℝ) by abel] at H
  exact H

end
end Theory.KitaevCut.Inset.Machine.Iron
