import InsetIronFrame

/-!
# Absolute errors in rectangular matrices

A board at denominator u approximates a real matrix with one uniform
error per entry. Products can use different denominators. No bound on
the number of errors or independence of errors is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Minor
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {p : Frame I} {q : Frame J} {s : Frame K}
    {X Y : Matrix I J ℝ} {Z : Matrix J K ℝ} {D : Matrix I K ℝ}
    {A B C : Board} {u v w h : ℕ} {a b d : ℝ}

structure Near (p : Frame I) (q : Frame J) (A : Board) (u : ℕ) (X : Matrix I J ℝ) (a : ℝ) : Prop where
  fits : Board.Fits p.n q.n A
  scale : 0 < u
  close : Box (X - A.mat p q u) a

omit [Fintype I] [Fintype J] in
theorem box_scale {U : Matrix I J ℝ} (c : ℝ) (hx : Box U a) : Box (c • U) (|c| * a) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i j) (abs_nonneg _)

theorem box_zero (I J : Type) : Box (0 : Matrix I J ℝ) 0 := by
  intro i j
  simp

theorem bounded {t : ℕ} (p : Frame I) (q : Frame J) (A : Board) (u : ℕ)
    (h : ∀ i < p.n, ∀ j < q.n, |A.cell i j| ≤ (t:ℤ)) :
    Box (A.mat p q u) ((t:ℝ)/u) := by
  intro i j
  rw [Board.mat,of_apply,abs_div,show |(u:ℝ)| = u from abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h _ (p.bound i) _ (q.bound j)) (Nat.cast_nonneg _)

def limit (A : Board) (u : ℕ) := (A.cap:ℝ)/u

theorem Near.grid (hx : Near p q A u X a) : Box (A.mat p q u) (limit A u) :=
  bounded p q A u hx.fits.limit

theorem Near.size (hx : Near p q A u X a) : Box X (a + limit A u) := by
  simpa only [sub_add_cancel] using hx.close.plus hx.grid

theorem Near.widen (hx : Near p q A u X a) (ha : a ≤ b) : Near p q A u X b :=
  ⟨hx.fits,hx.scale,hx.close.weaken ha⟩

theorem Near.pure (hx : Board.Fits p.n q.n A) (hu : 0 < u) :
    Near p q A u (A.mat p q u) 0 := by
  refine ⟨hx,hu,?_⟩
  rw [sub_self]
  exact box_zero _ _

theorem Near.add (hx : Near p q A u X a) (hy : Near p q B u Y b) :
    Near p q (A.add B) u (X+Y) (a+b) := by
  refine ⟨hx.fits.plus hy.fits,hx.scale,?_⟩
  have h : (A.add B).mat p q u = A.mat p q u + B.mat p q u := by
    ext; simp only [Board.mat,Board.add,of_apply,Matrix.add_apply,Int.cast_add,add_div]
  rw [h,add_sub_add_comm]
  exact hx.close.plus hy.close

theorem Near.sub (hx : Near p q A u X a) (hy : Near p q B u Y b) :
    Near p q (A.sub B) u (X-Y) (a+b) := by
  refine ⟨hx.fits.minus hy.fits,hx.scale,?_⟩
  have h : (A.sub B).mat p q u = A.mat p q u - B.mat p q u := by
    ext; simp only [Board.mat,Board.sub,of_apply,Matrix.sub_apply,Int.cast_sub,sub_div]
  rw [h,sub_sub_sub_comm]
  exact hx.close.minus hy.close

theorem Near.smul (hx : Near p q A u X a) (c : ℤ) (hv : 0 < v) :
    Near p q (A.scale c) (u*v) (((c:ℝ)/v) • X) (|(c:ℝ)/v| * a) := by
  refine ⟨hx.fits.scale_by c,Nat.mul_pos hx.scale hv,?_⟩
  have h : (A.scale c).mat p q (u*v) = ((c:ℝ)/v) • A.mat p q u := by
    ext; simp only [Board.mat,Board.scale,of_apply,Matrix.smul_apply,smul_eq_mul,
      Int.cast_mul,Nat.cast_mul,div_mul_div_comm,mul_comm (v:ℝ)]
  rw [h,← smul_sub]
  exact box_scale _ hx.close

def error (n : ℕ) (a b x y : ℝ) := (n:ℝ) * (a*(b+y)) + (n:ℝ) * (x*b)

omit [Fintype I] [Fintype K] in
theorem box_prod (hx : Box (X-Y) a) {T : Matrix J K ℝ} (hz : Box (Z-T) b)
    {x y : ℝ} (hy : Box Y x) (ht : Box T y) :
    Box (X*Z-Y*T) (error (Fintype.card J) a b x y) := by
  have hh := (hx.product (hz.plus ht)).plus (hy.product hz)
  rwa [sub_add_cancel,Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel] at hh

theorem Near.mul (hx : Near p q A u X a) (hz : Near q s B v Z b) :
    Near p s (Board.prod q.n A B) (u*v) (X*Z) (error q.n a b (limit A u) (limit B v)) := by
  refine ⟨hx.fits.times hz.fits,Nat.mul_pos hx.scale hz.scale,?_⟩
  rw [Board.product]
  simpa only [q.card] using box_prod hx.close hz.close hx.grid hz.grid

theorem Near.tmul (hx : Near p q A u X a) (hz : Near p s B v D b) :
    Near q s (Board.tProd p.n A B) (u*v) (Xᵀ*D) (error p.n a b (limit A u) (limit B v)) := by
  refine ⟨hx.fits.t_times hz.fits,Nat.mul_pos hx.scale hz.scale,?_⟩
  rw [Board.t_product]
  have h := hx.close.flip
  rw [transpose_sub] at h
  simpa only [p.card] using box_prod h hz.close hx.grid.flip hz.grid

end
end Theory.KitaevCut.Inset.Machine.Iron
