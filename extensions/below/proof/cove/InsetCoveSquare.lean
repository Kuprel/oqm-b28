import InsetCoveTest

/-!
# The rounding error in the symmetrized form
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

theorem adjusted (h : Near p p (slab p.n v.A) scale X (1/2^49)) :
    Near p p (v.part p.n) (scale*2)
      (Line.reflect X - (1/2^30 : ℝ) • (1 : Matrix I I ℝ)) (1/2^49) := by
  have ht := (h.add h.turn).smul 1 (by decide : 0 < (2:ℕ))
  have hd := Near.pure (p := p) (q := p) (diag_fit p.n (2^195:ℤ))
    (by decide : 0 < scale*2)
  have h1 : ((1:ℤ):ℝ)/(2:ℕ) = 1/2 := by norm_num
  have h2 : ((2^195:ℤ):ℝ)/(scale*2:ℕ) = 1/2^30 := by norm_num [scale]
  rw [h1,Bud.one_scale] at ht
  rw [diag_mat,h2] at hd
  exact (ht.sub hd).widen (by norm_num)

def factor (v : Cove) (p : Frame I) := (slab p.n v.C).mat p p scale

omit [DecidableEq I] in
theorem range (p : Frame I) (hn : p.n ≤ 1024) :
    4*((tProd p.n (slab p.n v.C) (slab p.n v.C)).cap+(2^223)*(v.part p.n).cap) ≤ radix := by
  change 4*(p.n*radius*radius+2^223*(radius+radius+(2^195:ℤ).natAbs)) ≤ radix
  exact le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)) _)) (by decide)

omit [DecidableEq I] in
theorem Checked.factor_near (h : v.Checked p.n M P Q G H) (hn : p.n ≤ 1024)
    (ha : Fits p.n p.n (v.part p.n)) :
    Near p p (v.part p.n) (scale*2) ((v.factor p)ᵀ * v.factor p) (1/2^180) := by
  have hr := h.read
  have hh := h.square
  simp only [Cove.read,Bool.and_eq_true] at hr
  simp only [Cove.square,loss_eq] at hh
  have ht := Near.pure (p := p) (q := p) (clipped_fit (fun i hi => (hr i hi).1)) scale_pos
  have hg := ht.tmul ht
  have he : error p.n 0 0 (limit (slab p.n v.C) scale) (limit (slab p.n v.C) scale) = 0 := by
    simp [error]
  rw [he] at hg
  exact (hg.snap_to (u := scale*2) (v := 2^223) ha (by decide) (by decide)
    (by decide : 0 < (2^258:ℕ)) (by decide) (range p hn) hh).widen (by norm_num [scale])

end Cove
end
end Theory.KitaevCut.Inset.Machine.Iron
