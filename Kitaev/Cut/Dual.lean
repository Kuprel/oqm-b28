import Kitaev.Cut.Join

/-!
# Reflection of the signed charge

An orthogonal change of basis exchanges the endpoints T and L and preserves D.
We construct it by reversing the two pieces of a join and applying a Hadamard
matrix to their interface. No choice of ground vector enters the construction.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Join
open Matrix
open scoped Kronecker Real
noncomputable section
variable {m n : ℕ} {e : ℝ}

def had : Bit := (√2 / 2) • (X + Z)
theorem had_X : had * X = Z * had := by
  rw [had, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, X_sq, Z_sq, add_comm]
theorem had_Z : had * Z = X * had := by
  rw [had, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, X_sq, Z_sq, add_comm]
theorem had_iso : had * hadᵀ = 1 := by
  have k : √2/2 * (√2/2) = 1/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [had, transpose_smul, transpose_add, X_tr, Z_tr, smul_mul_assoc, mul_smul_comm,
    smul_smul, k, add_mul, mul_add, mul_add, X_sq, Z_sq, ZX]
  module

def rev (m n : ℕ) : Cube (m+1+n) ≃ Cube m × Bool × Cube n :=
  (pack m n).symm.trans
    ⟨fun (x,i,y) => (y,i,x), fun (x,i,y) => (y,i,x), fun _ => rfl, fun _ => rfl⟩

theorem rev_box (A : Mat m) (S : Bit) (B : Mat n) :
    box B S A = (A ⊗ₖ (S ⊗ₖ B)).submatrix (rev m n) (rev m n) := by
  ext a b
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack m n).surjective a
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack m n).surjective b
  rw [box_at, submatrix_apply]
  simp only [rev, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk]
  change _ = A y y' * (S i j * B x x')
  ring

def reflect (H : Mat m) (K : Mat n) : Matrix (Cube (m+1+n)) (Cube (n+1+m)) ℝ :=
  (H ⊗ₖ (had ⊗ₖ K)).submatrix (rev m n) (pack n m).symm

theorem reflect_iso {H : Mat m} {K : Mat n} (h : H * Hᵀ = 1) (k : K * Kᵀ = 1) :
    reflect H K * (reflect H K)ᵀ = 1 := by
  unfold reflect
  rw [transpose_submatrix, show (H ⊗ₖ (had ⊗ₖ K))ᵀ = Hᵀ ⊗ₖ (hadᵀ ⊗ₖ Kᵀ) from rfl,
    submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, h, k, had_iso,
    one_kronecker_one, one_kronecker_one, submatrix_one_equiv]

theorem reflect_box {H A A' : Mat m} {K B B' : Mat n} {S S' : Bit}
    (h : H * A = A' * H) (u : had * S = S' * had) (k : K * B = B' * K) :
    reflect H K * box A S B = box B' S' A' * reflect H K := by
  rw [rev_box A' S' B', reflect, box, submatrix_mul_equiv, submatrix_mul_equiv,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, h, u, k]

structure Dual (e : ℝ) (H : Mat m) : Prop where
  iso : H * Hᵀ = 1
  left : H * T m = L m * H
  right : H * L m = T m * H
  charge : H * D e m = D e m * H

theorem dual_zero (e : ℝ) : Dual e (1 : Mat 0) := by
  constructor <;> simp [T, L]

theorem Dual.join {H : Mat m} {K : Mat n} (h : Dual e H) (k : Dual e K)
    (eq : n+1+m = m+1+n) :
    ∃ G : Mat (n+1+m), Dual e G ∧
      ∀ (A A' : Mat m) (S S' : Bit) (B B' : Mat n),
        H * A = A' * H → had * S = S' * had → K * B = B' * K →
        G * box A S B = (box B' S' A').submatrix
          (Equiv.cast (congrArg Cube eq)) (Equiv.cast (congrArg Cube eq)) * G := by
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
  refine ⟨G, ⟨?_, ?_, ?_, ?_⟩, fun _ _ _ _ _ _ ha hs hb => transport (reflect_box ha hs hb)⟩
  · unfold G
    rw [transpose_submatrix]
    exact (submatrix_mul_equiv (reflect H K) (reflect H K)ᵀ ι (Equiv.refl _) ι).trans
      (by rw [f, submatrix_one_equiv])
  · exact (transport ht).trans (by rw [show (L _).submatrix ι ι = _ from same L eq])
  · exact (transport hl).trans (by rw [show (T _).submatrix ι ι = _ from same T eq])
  · exact (transport hd).trans (by rw [show (D e _).submatrix ι ι = _ from same (D e) eq])

theorem exists_dual (e : ℝ) (n : ℕ) : ∃ H : Mat n, Dual e H := by
  induction n with
  | zero => exact ⟨_,dual_zero e⟩
  | succ n ih =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨G,g,_⟩ := (dual_zero e).join h (by omega)
    exact ⟨G,g⟩

end
end Theory.KitaevCut.Join

/-!
# Reflection on the ground line

Simplicity of the positive ground vector means that the two bases
related by reflection give the same test for nonnegative expectations.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Join
open Matrix
noncomputable section
variable {m : ℕ} {e s : ℝ} {H : Mat m} {u : Cube m → ℝ}

theorem Dual.ground (h : Dual e H) (he : 0 < e) (hu : Good (D e m) u s) :
    ∃ c : ℝ, H *ᵥ u = c • u ∧ c*c = 1 := by
  have st := site he m
  have hp := hu.pos st.neg st.conn
  let v := H *ᵥ u
  have hv : (D e m * D e m) *ᵥ v = (s^2) • v := by
    have h1 : D e m *ᵥ v = s • v := by
      unfold v
      rw [mulVec_mulVec, ← h.charge, ← mulVec_mulVec, hu.eig, mulVec_smul]
    rw [← mulVec_mulVec, h1, mulVec_smul, h1, smul_smul, pow_two]
  obtain ⟨x,_,least⟩ := Finset.exists_min_image Finset.univ (fun x => v x / u x)
    Finset.univ_nonempty
  let c := v x / u x
  have eq : v - c • u = 0 := by
    by_contra ne
    refine absurd (pos_of_nonneg st.neg st.conn (E := s^2) (fun y => ?_) ne ?_ x) ?_
    · have := (le_div_iff₀ (hp y)).mp (least y (Finset.mem_univ _))
      simpa [c] using this
    · rw [mulVec_sub, hv, mulVec_smul, hu.sq, smul_sub, smul_comm]
    · simp [c, div_mul_cancel₀ _ (hp x).ne']
  have iso : Hᵀ * H = 1 := mul_eq_one_comm.mp h.iso
  have norm : v ⬝ᵥ v = 1 := by
    unfold v
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, iso, one_mulVec, hu.unit]
  refine ⟨c, sub_eq_zero.mp eq, ?_⟩
  rw [sub_eq_zero.mp eq, dotProduct_smul, smul_dotProduct, hu.unit, smul_eq_mul, smul_eq_mul,
    mul_one] at norm
  exact norm

theorem Dual.projector (h : Dual e H) (he : 0 < e) (hu : Good (D e m) u s) :
    H * vecMulVec u u = vecMulVec u u * H := by
  obtain ⟨c,hc,one⟩ := h.ground he hu
  have iso : Hᵀ * H = 1 := mul_eq_one_comm.mp h.iso
  have hi : Hᵀ *ᵥ u = c • u := by
    conv_lhs => rw [← one_smul ℝ u, ← one, ← smul_smul, ← hc]
    rw [mulVec_smul, mulVec_mulVec, iso, one_mulVec]
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hi, hc]
  ext; simp [vecMulVec, mul_left_comm, mul_assoc]

def NN (M : Mat m) : Prop := ∀ x y, 0 ≤ M x y

theorem NN.add {A B : Mat m} (ha : NN A) (hb : NN B) : NN (A+B) :=
  fun x y => add_nonneg (ha x y) (hb x y)

theorem NN.mul {A B : Mat m} (ha : NN A) (hb : NN B) : NN (A*B) :=
  fun x y => Finset.sum_nonneg fun z _ => mul_nonneg (ha x z) (hb z y)

theorem NN.expect {A : Mat m} (ha : NN A) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ u ⬝ᵥ (A *ᵥ u) :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hu x)
    (Finset.sum_nonneg fun y _ => mul_nonneg (ha x y) (hu y))

theorem Dual.expect (h : Dual e H) (he : 0 < e) (hu : Good (D e m) u s)
    {R S : Mat m} (hr : NN R) (hs : H * S = R * H) : 0 ≤ u ⬝ᵥ (S *ᵥ u) := by
  obtain ⟨c,hc,_⟩ := h.ground he hu
  have iso : Hᵀ * H = 1 := mul_eq_one_comm.mp h.iso
  have eq : (H *ᵥ u) ⬝ᵥ (R *ᵥ (H *ᵥ u)) = u ⬝ᵥ (S *ᵥ u) := by
    rw [mulVec_mulVec, ← hs, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, iso, one_mulVec]
  rw [← eq, hc, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg c) (hr.expect hu.nonneg)

end
end Theory.KitaevCut.Join
