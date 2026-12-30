import InsetHoldRead

/-!
# Uniform response bounds from the two positive factors
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Hold
open Ends Ends.Line Galerkin Transfer Matrix Minor Board
open Guard (Rows)
noncomputable section
variable {I : Type} [Fintype I] {p : Frame I} {g : Hold}
    {A : Bool → Rows} {a : Basis I}

def Rate : ℝ := 1+1/2^26

theorem Checked.advance_step (h : g.Checked A p.n) (hp : p.n ≤ 128)
    (d : Bool) (ha : Near p p (slab p.n (A d)) scale (a.trans d) (1/2^218)) :
    Near p p (g.step p.n d) scale (g.matrix p * a.trans d) (1/2^185) := by
  have hh : ∀ i < p.n, g.walk A p.n d i = true := by cases d; exact h.zero; exact h.one
  simp only [walk,act_eq] at hh
  have hx := h.pure.mul ha
  have hcap : 4*(p.n*radius*radius+scale*radius) ≤ radix := by
    exact le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.mul_le_mul_right radius (Nat.mul_le_mul_right radius hp)) _)) (by decide)
  apply (hx.trim (h.sx d) hcap hh).widen
  rw [store,cap_value,cap_value]
  unfold error residue
  have hp' : (p.n:ℝ) ≤ 128 := by exact_mod_cast hp
  exact le_trans (b := (128:ℝ)*(0*(1/2^218+2^24))+128*(2^24*(1/2^218))+1/2^194)
    (by gcongr) (by norm_num)

theorem Checked.second_step (h : g.Checked A p.n) (hp : p.n ≤ 128)
    (d : Bool) (ha : Near p p (slab p.n (A d)) scale (a.trans d) (1/2^218)) :
    Near p p (g.direct A p.n d) (scale*scale) (pull (a.trans d) (g.matrix p)) (1/2^150) := by
  rw [direct,loss_eq,pull,Matrix.mul_assoc]
  apply (ha.tmul (h.advance_step hp d ha)).widen
  rw [step,cap_value,cap_value]
  unfold error
  have hp' : (p.n:ℝ) ≤ 128 := by exact_mod_cast hp
  exact le_trans (b := (128:ℝ)*(1/2^218*(1/2^185+2^24))+128*(2^24*(1/2^185)))
    (by gcongr) (by norm_num)

theorem cap_total {n : ℕ} (hn : n ≤ 128) :
    4*(top*(n*radius*radius+n*radius*radius)+(scale*bot)*(radius+scale+radius)) ≤ radix := by
  exact le_trans (b := 4*(top*(128*radius*radius+128*radius*radius)+
    (scale*bot)*(radius+scale+radius))) (by gcongr) (by decide)

variable [DecidableEq I]
theorem Checked.combine_step (h : g.Checked A p.n) (hp : p.n ≤ 128)
    (ha : ∀ d, Near p p (slab p.n (A d)) scale (a.trans d) (1/2^218)) :
    Near p p (g.tailCost p.n) scale (g.matrix p - 1 - Rate^2 •
      (pull (a.trans false) (g.matrix p) + pull (a.trans true) (g.matrix p))) (1/2^64) := by
  have hx := ((h.second_step hp false (ha false)).add
    (h.second_step hp true (ha true))).smul (top:ℤ) (by decide : 0 < bot)
  have he : ((top:ℤ):ℝ)/bot = Rate^2 := by norm_num [Rate,bot,top]
  rw [he,Nat.mul_assoc] at hx
  have hs := (h.sp.minus (diag_fit p.n scale)).minus h.sq
  have hr := hx.snap_to hs scale_pos (by decide) (by decide : 0 < 2^300) (by decide)
    (by simp only [direct,loss_eq,tProd,mix,Board.scale,Board.add,store,tailCost,slab,raw,
        Board.sub,diag,Int.natAbs_natCast]; exact cap_total hp) h.combined
  refine ⟨h.sq,scale_pos,?_⟩
  have hc := hr.close.reverse
  rw [sub_mat,sub_mat,diag_mat] at hc
  have hscl : ((scale:ℤ):ℝ)/scale = 1 := by norm_num [scale]
  rw [hscl,one_smul,sub_right_comm] at hc
  exact hc.weaken (by norm_num [Rate,bot,scale])

theorem Checked.energy (h : g.Checked A p.n) (hp : p.n ≤ 128)
    (ha : ∀ d, Near p p (slab p.n (A d)) scale (a.trans d) (1/2^218)) : Strong a := by
  have hm : p.n ≤ 4096 := by omega
  refine strong_of_energy a (h.reserve hp) (by norm_num [Rate] : 1 < Rate) ?_ h.diagBound
  refine (from_factor (h.combine_step hp ha) h.se hm ?_ le_rfl
    (Storage.factor_range hm) h.final).psd
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_one, pull,
    transpose_mul, transpose_transpose, h.sym, Matrix.mul_assoc]

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Hold
