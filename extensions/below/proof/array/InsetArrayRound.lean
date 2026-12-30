import InsetArrayPrecision

/-!
# Rescaling an array checked at another denominator

A signed difference is tested on all its integer coefficients. This
also covers coefficients with small exact rational prefactors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Ends Ends.Line Matrix Minor
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {p : Frame I} {q : Frame J}
    {A B : Board} {a : ℝ} {X : Matrix I J ℝ} {u v k : ℕ}

def snap (n k v : ℕ) (A B : Board) := (A.sub (B.scale v)).check n k

theorem recover_at (p : Frame I) (q : Frame J) (A : Board) (u : ℕ) (hv : 0 < v) :
    (A.scale v).mat p q (u*v) = A.mat p q u := by
  ext i j
  have hh : (v:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hv)
  simp only [Board.mat,Board.scale,of_apply,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    _root_.mul_comm (u:ℝ) (v:ℝ),mul_div_mul_left _ _ hh]

theorem snap_bound (ha : Board.Fits p.n q.n A) (hb : Board.Fits p.n q.n B)
    (hv : 0 < v) (hk : 0 < k) (hs : 4*k ≤ radix)
    (hc : 4*(A.cap+v*B.cap) ≤ radix) (h : ∀ i < p.n, snap q.n k v A B i = true) :
    Box (A.mat p q (u*v) - B.mat p q u) ((k:ℝ)/((u:ℝ)*v)) := by
  have ht := (ha.minus (hb.scale_by v)).checked hk hs
    (by simpa only [Board.sub,Board.scale,Int.natAbs_natCast] using hc) h
  have hh := bounded p q _ (u*v) ht
  rwa [sub_mat,recover_at _ _ _ _ hv,Nat.cast_mul] at hh

theorem Near.snap_to (ha : Near p q A (u*v) X a) (hb : Board.Fits p.n q.n B)
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) (hs : 4*k ≤ radix)
    (hc : 4*(A.cap+v*B.cap) ≤ radix) (h : ∀ i < p.n, snap q.n k v A B i = true) :
    Near p q B u X (a+(k:ℝ)/((u:ℝ)*v)) := by
  refine ⟨hb,hu,?_⟩
  simpa only [sub_add_sub_cancel] using ha.close.plus
    (snap_bound (u := u) ha.fits hb hv hk hs hc h)

theorem Near.shift_to (ha : Near p q A u X a) (hb : Board.Fits p.n q.n B)
    (hk : 0 < k) (hs : 4*k ≤ radix) (hc : 4*(A.cap+B.cap) ≤ radix)
    (h : ∀ i < p.n, (A.sub B).check q.n k i = true) :
    Near p q B u X (a+(k:ℝ)/u) := by
  have hh := bounded p q _ u ((ha.fits.minus hb).checked hk hs hc h)
  rw [sub_mat] at hh
  refine ⟨hb,ha.scale,?_⟩
  simpa only [sub_add_sub_cancel] using ha.close.plus hh

theorem Storage.low_budget {n : ℕ} (hn : n ≤ 40) : budget n fine ≤ 1/2^158 := by
  have hn' : (n:ℝ) ≤ 40 := by exact_mod_cast hn
  have hh : budget n fine ≤ budget 40 fine := by
    unfold budget
    dsimp only [error,fine,scale,radius,residue]
    gcongr
  exact hh.trans (by norm_num [budget,error,fine,scale,radius,residue])

end
end Theory.KitaevCut.Inset.Machine.Iron
