import InsetRelayTest
import InsetRayEquation

/-!
# Product rules with measured coefficient bounds

Bounds for the input matrices can be tighter than the maximum
permitted by their encoding. These versions use both bounds supplied
by the caller.
-/
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Ends.Line Matrix Minor
noncomputable section
variable {I J K N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    {p : Frame I} {q : Frame J} {r : Frame K} {s : Frame N}
    {u v : ℕ} {A B : Board} {a b x y : ℝ}

theorem Near.times_small {X : Matrix I J ℝ} {W : Matrix J K ℝ}
    (ha : Near p q A u X a) (hb : Near q r B v W b)
    (hg : Box (A.mat p q u) x) (hh : Box (B.mat q r v) y) :
    Near p r (Board.prod q.n A B) (u*v) (X*W) (error q.n a b x y) := by
  refine ⟨ha.fits.times hb.fits,Nat.mul_pos ha.scale hb.scale,?_⟩
  rw [Board.product]
  simpa only [q.card] using box_prod ha.close hb.close hg hh

theorem Near.t_times_small {X : Matrix I J ℝ} {W : Matrix I K ℝ}
    (ha : Near p q A u X a) (hb : Near p r B v W b)
    (hg : Box (A.mat p q u) x) (hh : Box (B.mat p r v) y) :
    Near q r (Board.tProd p.n A B) (u*v) (Xᵀ*W) (error p.n a b x y) := by
  refine ⟨ha.fits.t_times hb.fits,Nat.mul_pos ha.scale hb.scale,?_⟩
  rw [Board.t_product]
  have h := ha.close.flip
  rw [transpose_sub] at h
  simpa only [p.card] using box_prod h hb.close hg.flip hh

theorem Near.left_small {X : Matrix I J ℝ} {W : N → Matrix J K ℝ}
    (hx : Near p q A u X a) (hw : Near (q.times r) s B v (bundle W) b) (h : 0 < r.n)
    (gA : Box (A.mat p q u) x) (gB : Box (B.mat (q.times r) s v) y) :
    Near (p.times r) s (Board.left q.n r.n A B) (u*v) (bundle fun t => X * W t)
      (error q.n a b x y) := by
  refine ⟨hx.fits.left hw.fits h,Nat.mul_pos hx.scale hw.scale,?_⟩
  rintro ⟨i,k⟩ t
  have hg : Box (Iron.slice (B.mat (q.times r) s v) t) y :=
    fun j k => gB (j,k) t
  have hh := box_prod hx.close (hw.slice t) gA hg
  rw [q.card,← Board.slice_left] at hh
  exact hh i k

theorem Near.right_small {X : Matrix K J ℝ} {W : N → Matrix I J ℝ}
    (hx : Near r q A u X a) (hw : Near (p.times q) s B v (bundle W) b) (h : 0 < r.n)
    (gA : Box (A.mat r q u) x) (gB : Box (B.mat (p.times q) s v) y) :
    Near (p.times r) s (Board.right q.n r.n A B) (u*v) (bundle fun t => W t * Xᵀ)
      (error q.n b a y x) := by
  refine ⟨hx.fits.right hw.fits h,Nat.mul_pos hx.scale hw.scale,?_⟩
  rintro ⟨i,k⟩ t
  have hg : Box (Iron.slice (B.mat (p.times q) s v) t) y :=
    fun i j => gB (i,j) t
  have hc := hx.close.flip
  rw [transpose_sub] at hc
  have hh := box_prod (hw.slice t) hc hg gA.flip
  rw [q.card,← Board.slice_right] at hh
  exact hh i k

end
end Theory.KitaevCut.Inset.Machine.Iron
