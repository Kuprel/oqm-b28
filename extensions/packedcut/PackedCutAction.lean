import PackedCutDigit

/-!
# Integer matrix-vector multiplication on the cut
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def flipHead : ∀ n, Cube n → Cube n
  | 0 => id
  | _+1 => Sum.elim Sum.inr Sum.inl

noncomputable def act (b : ℤ) : ∀ n, (Cube n → ℤ) → Cube n → ℤ
  | 0, v => fun x => (b-1) * v x
  | n+1, v => Sum.elim
     (fun x => act b n (v ∘ Sum.inl) x + b * v (Sum.inr x))
     (fun x => b * v (Sum.inl x) - act b n (v ∘ Sum.inr) x -
        2 * v (Sum.inr (flipHead n x)))

def inc (n : ℕ) (v : Cube n → ℤ) (x : Cube n) := act 1 n v x - act 0 n v x

def vec (v : Cube n → ℤ) : Column n := fun x => v x

theorem flipHead_mul (n : ℕ) (v : Column n) (x : Cube n) :
    (T n *ᵥ v) x = v (flipHead n x) := by
  cases n with
  | zero => rw [T, one_mulVec]; rfl
  | succ n =>
    change (fromBlocks (0 : Matrix (Cube n) (Cube n) ℝ) 1 1 0 *ᵥ (v : Cube n ⊕ Cube n → ℝ)) x = _
    erw [fromBlocks_mulVec]
    cases x <;> simp only [Sum.elim_inl,Sum.elim_inr,zero_mulVec,one_mulVec,zero_add,
      add_zero] <;> rfl

theorem cast_act (b : ℤ) (n : ℕ) (v : Cube n → ℤ) (x : Cube n) :
    (act b n v x : ℝ) = (D b n *ᵥ vec v) x := by
  induction n with
  | zero =>
    rw [D,smul_mulVec,one_mulVec]
    simp [act,vec]
  | succ n ih =>
    change _ = (P (↑b) 1 (D (↑b) n) (T n) *ᵥ (vec v : Cube n ⊕ Cube n → ℝ)) x
    erw [P,fromBlocks_mulVec]
    have fl (x : Cube n) : (T n *ᵥ (vec v ∘ Sum.inr)) x =
        ((v (Sum.inr (flipHead n x))) : ℝ) := flipHead_mul _ _ _
    cases x with
    | inl x =>
      simp only [act,Sum.elim_inl,Int.cast_add,Int.cast_mul,ih,smul_mulVec,one_mulVec,
        Pi.add_apply,Pi.smul_apply,one_mul,smul_eq_mul]
      rfl
    | inr x =>
      simp only [act,Sum.elim_inr,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,ih,smul_mulVec,
        sub_mulVec,neg_mulVec,one_mulVec,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,
        one_mul,smul_eq_mul]
      erw [fl x,← add_sub_assoc,← sub_eq_add_neg]
      rfl

theorem cast_inc (n : ℕ) (v : Cube n → ℤ) (x : Cube n) :
    (inc n v x : ℝ) = (direction n *ᵥ vec v) x := by
  rw [inc,Int.cast_sub,cast_act,cast_act,Int.cast_one,Int.cast_zero,affine 1 0,
    sub_zero,one_smul,add_mulVec,Pi.add_apply,add_sub_cancel_left]

theorem act_le (b : ℤ) (n : ℕ) (v : Cube n → ℤ) {u : ℤ} (hu : 0 ≤ u)
    (hv : ∀ x, |v x| ≤ u) (x : Cube n) :
    |act b n v x| ≤ (((n:ℤ)+1)*|b| + (2*n+1)) * u := by
  induction n with
  | zero =>
    simp only [act,abs_mul,Nat.cast_zero,zero_add,one_mul,mul_zero]
    exact mul_le_mul (by simpa using abs_sub b 1) (hv x) (abs_nonneg _) (by positivity)
  | succ n ih =>
    have w (x : Cube (n+1)) : |b * v x| ≤ |b| * u := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _)
    cases x with
    | inl x =>
      simp only [act,Sum.elim_inl,Nat.cast_succ]
      refine (abs_add_le _ _).trans ((add_le_add
        (ih (v ∘ Sum.inl) (fun _ => hv _) x) (w _)).trans ?_)
      nlinarith
    | inr x =>
      simp only [act,Sum.elim_inr,Nat.cast_succ]
      have h2 : |2 * v (Sum.inr (flipHead n x))| ≤ 2*u := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (hv _) (by norm_num)
      refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
        (add_le_add (w _) (ih (v ∘ Sum.inr) (fun _ => hv _) x))) h2).trans ?_)
      linarith

theorem inc_le (n : ℕ) (v : Cube n → ℤ) {u : ℤ} (hu : 0 ≤ u)
    (hv : ∀ x, |v x| ≤ u) (x : Cube n) :
    |inc n v x| ≤ (5*(n:ℤ)+3) * u := by
  refine (abs_sub _ _).trans ((add_le_add (act_le 1 _ _ hu hv x) (act_le 0 _ _ hu hv x)).trans ?_)
  rw [abs_one,abs_zero]
  linarith

end
end Theory.KitaevCut.PackedCut
