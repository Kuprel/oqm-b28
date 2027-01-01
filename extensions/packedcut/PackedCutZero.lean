import PackedCutAction

/-!
# Integer residuals and uniqueness of a bounded expansion
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem residual_zero {B : ℤ} (hb : 0 < B) (m : ℕ) (c : ℕ → ℤ)
    (hc : ∀ j < m, |c j| < B) (h : ∑ i ∈ Finset.range m, B^i * c i = 0) :
    ∀ i < m, c i = 0 := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ',pow_zero,one_mul] at h
    simp only [pow_succ',mul_assoc,← Finset.mul_sum] at h
    have e : c 0 = 0 := by
      have d : B ∣ c 0 := ⟨-∑ i ∈ Finset.range m, B^i * c (i+1),by rw [mul_neg]; linarith⟩
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
      have p : (↑(c 0).natAbs : ℤ) < ↑B.natAbs := by
        rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hb]
        exact hc 0 (by omega)
      exact_mod_cast p
    rw [e,add_zero] at h
    intro i hi
    cases i with
    | zero => exact e
    | succ i =>
      exact ih (fun i => c (i+1)) (fun j hj => hc _ (by omega))
        ((mul_eq_zero.mp h).resolve_left hb.ne') i (by omega)

theorem residual_real {B : ℤ} (hb : 0 < B) (m : ℕ) (c : ℕ → ℤ)
    (hc : ∀ j < m, |c j| < B)
    (h : ∑ i ∈ Finset.range m, (B:ℝ)^i * (c i:ℝ) = 0) :
    ∀ i < m, c i = 0 := by
  apply residual_zero hb m c hc
  have e : (↑(∑ i ∈ Finset.range m, B^i * c i) : ℝ) = 0 := by
    push_cast
    exact h
  exact_mod_cast e

variable {u : ℤ} (v : ℕ → Cube n → ℤ) (A : ℕ → ℤ)

def prev : ℕ → Cube n → ℤ
  | 0 => fun _ => 0
  | j+1 => inc n (v j)

def err (x : Cube n) (i : ℕ) : ℤ :=
  act 0 n (v i) x + prev v i x - (if x = vac n then A i else 0)

theorem err_le (hu : 0 ≤ u) (hv : ∀ i x, |v i x| ≤ u)
    (ha : ∀ i < m+1, |A i| ≤ u) (x : Cube n) (hi : i < m+1) :
    |err v A x i| ≤ (7*(n:ℤ)+5)*u := by
  have e : |if x = vac n then A i else 0| ≤ u := by
    split
    · exact ha i hi
    · simpa
  have w : |prev v i x| ≤ (5*(n:ℤ)+3)*u := by
    cases i with
    | zero => rw [prev,abs_zero]; positivity
    | succ i => exact inc_le n _ hu (hv i) _
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (act_le 0 _ _ hu (hv i) x) w)) e).trans ?_)
  rw [abs_zero]
  linarith

theorem cast_err (x : Cube n) (i : ℕ) :
    (err v A x i : ℝ) = (D 0 n *ᵥ vec (v i)) x + ↑(prev v i x)
                          - (A i:ℝ) * delta n x := by
  rw [err,Int.cast_sub,Int.cast_add,cast_act,Int.cast_zero]
  unfold delta
  split <;> simp

def realCol (v : ℕ → Cube n → ℤ) : ℕ → Column n := fun i => vec (v i)

theorem err_sum (hv : v m = 0) (t : ℝ) (x : Cube n) :
    ∑ i ∈ Finset.range (m+1), t^i * ↑(err v A x i) =
      (D t n *ᵥ curve m (realCol v) t) x - poly m (fun i => ↑(A i)) t * delta n x := by
  simp only [cast_err,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [affine t 0,sub_zero,add_mulVec,Pi.add_apply,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  congr 1
  · congr 1
    · rw [sum_range_succ,hv,show vec (0 : Cube n → ℤ) = 0 by funext y; simp [vec],
        mulVec_zero,Pi.zero_apply,mul_zero,add_zero]
      simp only [curve,realCol,mulVec_sum,mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    · rw [sum_range_succ',prev,Int.cast_zero,mul_zero,add_zero]
      simp only [curve,realCol,mulVec_sum,mulVec_smul,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Finset.mul_sum,prev,cast_inc,pow_succ',mul_assoc]
  · simp only [poly,Finset.sum_mul,mul_assoc]

theorem certify {B : ℤ} (hb : 0 < B) (hu : 0 ≤ u) (hw : (7*(n:ℤ)+5)*u < B)
    (h0 : v m = 0) (hv : ∀ i x, |v i x| ≤ u) (ha : ∀ i < m+1, |A i| ≤ u)
    (he : ∀ x, (D B n *ᵥ curve m (realCol v) B) x =
        poly m (fun i => ↑(A i)) B * delta n x) :
    Witness m (delta n) (realCol v) (fun i => ↑(A i)) := by
  have e (x : Cube n) (i : ℕ) (hi : i < m+1) :
      (D 0 n *ᵥ vec (v i)) x + (prev v i x:ℝ) = (A i:ℝ) * delta n x := by
    have h := residual_real hb (m+1) (err v A x)
      (fun j hj => (err_le v A hu hv ha x hj).trans_lt hw)
      (by rw [err_sum v A h0,he,sub_self]) i hi
    have r := cast_err v A x i
    rw [h,Int.cast_zero,eq_comm,sub_eq_zero] at r
    exact r
  refine ⟨admissible_delta n,?_,?_,?_⟩
  · funext x
    simp [realCol,h0,vec]
  · funext x
    simpa [prev,realCol] using e x 0 (by omega)
  · intro j hj
    funext x
    simpa only [prev,cast_inc,Pi.add_apply,Pi.smul_apply,smul_eq_mul,realCol] using
      e x (j+1) (by omega)

end
end Theory.KitaevCut.PackedCut
