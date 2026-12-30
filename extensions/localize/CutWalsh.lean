import CutLocation

/-!
# Constructing the reflection for every size

This fixes the particular witness of the cut reflection theorem. Keeping
it explicit allows the same matrix to be used throughout the sweep.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Localization
open Matrix Join Filter Set KitaevLimit
open scoped Topology Kronecker Real
noncomputable section

variable {m n : ℕ} {e : ℝ}

def merged (H : Mat m) (K : Mat n) (eq : n+1+m = m+1+n) : Mat (n+1+m) :=
  (reflect H K).submatrix (Equiv.cast (congrArg Cube eq)) id

/-- The calculation of Join.Dual.join, with the resulting matrix specified. -/
theorem merged_dual {H : Mat m} {K : Mat n} (h : Dual e H) (k : Dual e K)
    (eq : n+1+m = m+1+n) : Dual e (merged H K eq) := by
  have f := reflect_iso h.iso k.iso
  have ht : reflect H K * T (n+1+m) = L (m+1+n) * reflect H K := by
    rw [t_join m n, l_join n m]
    exact reflect_box h.left had_X (by simp)
  have hl : reflect H K * L (n+1+m) = T (m+1+n) * reflect H K := by
    rw [l_join m n, t_join n m]
    exact reflect_box (by simp) had_Z k.right
  have hd : reflect H K * D e (n+1+m) = D e (m+1+n) * reflect H K := by
    rw [d_join e m n, d_join e n m, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
    have a : H * (D e m + L m) = (D e m + T m) * H := by
      rw [mul_add, h.charge, h.right, add_mul]
    have b : K * (D e n + T n) = (D e n + L n) * K := by
      rw [mul_add, k.charge, k.left, add_mul]
    rw [reflect_box a had_X (show K * 1 = 1 * K by simp),
      reflect_box (show H * 1 = 1 * H by simp) had_Z b,
      reflect_box h.right (show had * 1 = 1 * had by simp) k.left]
    congr 1; exact add_comm _ _
  let ι := Equiv.cast (congrArg Cube eq)
  let G := (reflect H K).submatrix ι id
  have transport {A : Mat (n+1+m)} {B : Mat (m+1+n)}
      (u : reflect H K * A = B * reflect H K) : G * A = B.submatrix ι ι * G := by
    rw [show G = (reflect H K).submatrix ι id from rfl, submatrix_mul_equiv, ← u]
    exact (submatrix_mul_equiv (reflect H K) A ι (Equiv.refl _) id)
  have same (M : ∀ r, Mat r) {a b : ℕ} (hab : a = b) :
      (M b).submatrix (Equiv.cast (congrArg Cube hab)) (Equiv.cast (congrArg Cube hab)) = M a := by
    subst b; rfl
  change Dual e G
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold G
    rw [transpose_submatrix]
    exact (submatrix_mul_equiv (reflect H K) (reflect H K)ᵀ ι (Equiv.refl _) ι).trans
      (by rw [f, submatrix_one_equiv])
  · exact (transport ht).trans (by rw [show (L _).submatrix ι ι = _ from same L eq])
  · exact (transport hl).trans (by rw [show (T _).submatrix ι ι = _ from same T eq])
  · exact (transport hd).trans (by rw [show (D e _).submatrix ι ι = _ from same (D e) eq])

theorem pack_zero (m n : ℕ) : pack n m (vac m,false,vac n) = vac (n+1+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change pack n (m+1) (Sum.inl (vac m),false,vac n) = Sum.inl (vac (n+1+m))
    rw [pack_inl,ih]

theorem vac_cast {a b : ℕ} (h : a=b) :
    Equiv.cast (congrArg Cube h) (vac a) = vac b := by
  subst b
  rfl

theorem merged_row {H : Mat m} {K : Mat n} (h : ∀ i, 0 < H (vac m) i)
    (k : ∀ i, 0 < K (vac n) i) (eq : n+1+m = m+1+n) :
    ∀ i, 0 < merged H K eq (vac (n+1+m)) i := by
  intro i
  obtain ⟨⟨x,j,y⟩,rfl⟩ := (pack n m).surjective i
  rw [merged,submatrix_apply,vac_cast eq,reflect,submatrix_apply,id_eq,
    Equiv.symm_apply_apply]
  have p : rev m n (vac (m+1+n)) = (vac m,false,vac n) := by
    rw [← pack_zero]
    simp [rev]
  rw [p]
  change 0 < H (vac m) x * (had false j * K (vac n) y)
  refine mul_pos (h x) (mul_pos ?_ (k y))
  cases j <;> simp [had,X,Z]

def walsh : ∀ n, Mat n :=
  Nat.rec (motive := fun n => Mat n) 1
    (fun n W => merged (1 : Mat 0) W (by omega))

theorem walsh_zero : walsh 0 = 1 := rfl

theorem walsh_succ (n : ℕ) : walsh (n+1) = merged (1 : Mat 0) (walsh n) (by omega) := rfl

theorem walsh_sweep (n : ℕ) : Sweep (walsh n) := by
  induction n with
  | zero =>
    rw [walsh_zero]
    refine ⟨fun s _ => dual_zero s,?_⟩
    intro i
    have hi : i = vac 0 := Subsingleton.elim (α := Unit) i _
    rw [hi,Matrix.one_apply_eq]
    exact zero_lt_one
  | succ n ih =>
    rw [walsh_succ]
    refine ⟨fun s hs => merged_dual (dual_zero s) (ih.dual s hs) _,?_⟩
    exact merged_row (walsh_sweep_base) ih.row _
    where
      walsh_sweep_base : ∀ i, 0 < (1 : Mat 0) (vac 0) i := by
        intro i
        have hi : i = vac 0 := Subsingleton.elim (α := Unit) i _
        rw [hi,Matrix.one_apply_eq]
        exact zero_lt_one

/-- The next Walsh sign uses the parity of the entire left input and
the first bit of the right input. -/
theorem walsh_step (x : Cube n) (i j : Bool) (y : Cube n)
    (eq : n+1 = 0+1+n) :
    walsh (n+1) ((Equiv.cast (congrArg Cube eq)).symm
      (pack 0 n (x,i,vac 0))) (pack n 0 (vac 0,j,y)) =
      had i j * walsh n x y := by
  rw [walsh_succ,merged,submatrix_apply]
  change reflect (1 : Mat 0) (walsh n)
    (Equiv.cast (congrArg Cube eq) ((Equiv.cast (congrArg Cube eq)).symm
       (pack 0 n (x,i,vac 0)))) (pack n 0 (vac 0,j,y)) = _
  rw [Equiv.apply_symm_apply,reflect,submatrix_apply,Equiv.symm_apply_apply]
  have p : rev 0 n (pack 0 n (x,i,vac 0)) = (vac 0,i,x) := by
    simp [rev]
  rw [p]
  change (1 : Mat 0) (vac 0) (vac 0) * (had i j * walsh n x y) = _
  rw [Matrix.one_apply_eq,one_mul]

end
end Theory.KitaevCut.Localization
