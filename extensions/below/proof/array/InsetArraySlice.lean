import InsetPlateComplete
import InsetMetalBlock

/-!
# Fixed point arrays of rectangular matrices

The last coordinate is the linear combination index. Both matrix
actions are computed without interleaving the individual columns.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Ends.Line Matrix Minor
noncomputable section
variable {I J K N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    {p : Frame I} {q : Frame J} {r : Frame K} {s : Frame N}
    {u v : ℕ} {A B : Board} {a b : ℝ}

def slice (W : Matrix (I × K) N ℝ) (t : N) := Matrix.of fun i j => W (i,j) t

theorem Board.slice_left (p : Frame I) (q : Frame J) (r : Frame K) (s : Frame N)
    (A B : Board) (u v : ℕ) (t : N) :
    slice ((left q.n r.n A B).mat (p.times r) s (u*v)) t =
      A.mat p q u * slice (B.mat (q.times r) s v) t := by
  ext i k
  simp only [slice,mat,left,mix,Frame.times,Matrix.of_apply,Guard.total_eq,
    Frame.quotient (r.bound k),Nat.mul_add_mod_of_lt (r.bound k),Int.cast_sum,Int.cast_mul,
    Nat.cast_mul,Matrix.mul_apply,div_mul_div_comm,← Finset.sum_div]
  rw [← q.sum]

theorem Board.slice_right (p : Frame I) (q : Frame J) (r : Frame K) (s : Frame N)
    (A B : Board) (u v : ℕ) (t : N) :
    slice ((right q.n r.n A B).mat (p.times r) s (u*v)) t =
      slice (B.mat (p.times q) s v) t * (A.mat r q u)ᵀ := by
  ext i k
  simp only [slice,mat,right,mix,Frame.times,Matrix.of_apply,Guard.total_eq,
    Frame.quotient (r.bound k),Nat.mul_add_mod_of_lt (r.bound k),Int.cast_sum,Int.cast_mul,
    Nat.cast_mul,Matrix.mul_apply,Matrix.transpose_apply,div_mul_div_comm,← Finset.sum_div]
  rw [← q.sum]
  simp only [_root_.mul_comm]

omit [Fintype I] [Fintype K] [Fintype N] in
theorem slice_bound {X Y : Matrix (I × K) N ℝ}
    (h : Box (X - Y) a) (t : N) :
    Box (slice X t - slice Y t) a := fun i k => h (i,k) t

omit [Fintype I] [Fintype K] [Fintype N] in
theorem slice_bundle (X : N → Matrix I K ℝ) (t : N) : slice (bundle X) t = X t := by
  ext; rfl

theorem Near.slice {X : N → Matrix I K ℝ} (h : Near (p.times r) s B v (bundle X) b) (t : N) :
    Box (X t - Iron.slice (B.mat (p.times r) s v) t) b :=
  (slice_bundle X t) ▸ slice_bound h.close t

theorem Near.left {X : Matrix I J ℝ} {W : N → Matrix J K ℝ}
    (hx : Near p q A u X a) (hw : Near (q.times r) s B v (bundle W) b) (h : 0 < r.n) :
    Near (p.times r) s (Board.left q.n r.n A B) (u*v) (bundle fun t => X * W t)
      (error q.n a b (limit A u) (limit B v)) := by
  refine ⟨hx.fits.left hw.fits h,Nat.mul_pos hx.scale hw.scale,?_⟩
  rintro ⟨i,k⟩ t
  have hg : Box (Iron.slice (B.mat (q.times r) s v) t) (limit B v) :=
    fun j k => hw.grid (j,k) t
  have hh := box_prod hx.close (hw.slice t) hx.grid hg
  rw [q.card,← Board.slice_left] at hh
  exact hh i k

theorem Near.right {X : Matrix K J ℝ} {W : N → Matrix I J ℝ}
    (hx : Near r q A u X a) (hw : Near (p.times q) s B v (bundle W) b) (h : 0 < r.n) :
    Near (p.times r) s (Board.right q.n r.n A B) (u*v) (bundle fun t => W t * Xᵀ)
      (error q.n b a (limit B v) (limit A u)) := by
  refine ⟨hx.fits.right hw.fits h,Nat.mul_pos hx.scale hw.scale,?_⟩
  rintro ⟨i,k⟩ t
  have hg : Box (Iron.slice (B.mat (p.times q) s v) t) (limit B v) :=
    fun i j => hw.grid (i,j) t
  have hc := hx.close.flip
  rw [transpose_sub] at hc
  have hh := box_prod (hw.slice t) hc hg hx.grid.flip
  rw [q.card,← Board.slice_right] at hh
  exact hh i k

end
end Theory.KitaevCut.Inset.Machine.Iron
