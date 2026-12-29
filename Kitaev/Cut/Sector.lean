import Kitaev.Cut.Link
import Kitaev.SpinEstimate

/-!
# Recovering the cut energy in the real model

The vectors used for the trial states in Link span one sector over the
complex numbers. Parity supplies the other sector and preserves the energy.
Consequently the lowest cut energy occurs in the real signed model with
both end terms restored.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set UnsolvedTargets UnsolvedTargets.Kitaev ManyBitPauli KitaevLimit
  KitaevBlock KitaevBound KitaevPauli
noncomputable section
variable {n : ℕ} {e α : ℝ}

private theorem cast_zero (n : ℕ) : cast n 0 = 0 := by
  simpa [show (0 : Cube n → ℝ) = fun _ => 0 from rfl] using cast_lin n 0 0 0 0

private theorem slices (v w : Bits (n+1) → ℂ) :
    v ⬝ᵥ w = (fun y => v (Fin.cons 0 y)) ⬝ᵥ (fun y => w (Fin.cons 0 y)) +
      (fun y => v (Fin.cons 1 y)) ⬝ᵥ (fun y => w (Fin.cons 1 y)) := by
  rw [dotProduct, ← (peel n).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

private theorem par_slice (v : Bits (n+1) → ℂ) (i : Fin 2) :
    (fun y => (parity (n+1) *ᵥ v) (Fin.cons i y)) =
      (if i = 1 then (-1:ℂ) else 1) • (parity n *ᵥ fun y => v (Fin.cons i y)) := by
  funext y
  rw [parity_front, front_vec, Fin.cons_zero, Fin.sum_univ_two, Pi.smul_apply]
  have t : (fun j : Fin n => (Fin.cons i y : Bits (n+1)) j.succ) = y := by ext; simp
  rw [t]; fin_cases i <;> simp [Qubit.σz]

set_option maxHeartbeats 650000 in
private theorem separates : ∀ (n : ℕ) (v : Bits (n+1) → ℂ),
    (∀ u, v ⬝ᵥ cast n u = 0) →
    (∀ u, v ⬝ᵥ (parity (n+1) *ᵥ cast n u) = 0) → v = 0
  | 0, v, h, g => by
    specialize h (fun _ => 1)
    specialize g (fun _ => 1)
    rw [slices] at h g
    rw [par_slice, par_slice, parity_zero] at g
    simp [dotProduct, cast, Φ] at h g
    funext x
    obtain ⟨⟨i,y⟩,rfl⟩ := (peel 0).symm.surjective x
    rw [peel_symm, Pi.zero_apply, Subsingleton.elim y ((inferInstance : Unique (Fin 0 → Fin 2)).default)]
    have zero {a b : ℂ} (ha : a+b = 0) (hb : a + -b = 0) : a = 0 ∧ b = 0 := by
      constructor
      · linear_combination (ha + hb) / 2
      · linear_combination (ha - hb) / 2
    fin_cases i
    · exact (zero h g).1
    · exact (zero h g).2
  | n+1, v, h, g => by
    have sg : (sgn n : ℂ) ≠ 0 := by simp [sgn]
    have a (i : Fin 2) : (fun y => v (Fin.cons i y)) = 0 := by
      apply separates n
      · intro u
        have a := h (Sum.elim u 0)
        have b := h (Sum.elim 0 u)
        erw [slices, cast_cons, cast_cons] at a b
        simp [show cast n (fun _ => 0) = 0 from cast_zero n, dotProduct_smul, sg] at a b
        fin_cases i
        · exact b
        · exact a
      · intro u
        have a := g (Sum.elim u 0)
        have b := g (Sum.elim 0 u)
        erw [slices, par_slice, par_slice, cast_cons, cast_cons] at a b
        simp only [Sum.elim_inl, Sum.elim_inr,
          show ((0:Fin 2) = 1) = False by simp, ite_false, ite_true, mulVec_smul, dotProduct_smul,
          smul_eq_mul] at a b
        simp [show cast n (fun _ => 0) = 0 from cast_zero n,sg] at a b
        fin_cases i
        · exact b
        · exact a
    funext x
    obtain ⟨⟨i,y⟩,rfl⟩ := (peel (n+1)).symm.surjective x
    exact congrFun (a i) y

private theorem parity_commutes (n : ℕ) (α : ℝ) :
    energy (block n α) * parity (n+1) = parity (n+1) * energy (block n α) := by
  have h : parity (n+1) * block n α = -(block n α * parity (n+1)) := by
    rw [block, mul_add, add_mul, parity_line, mul_smul_comm, smul_mul_assoc]
    have hb : parity (n+1) * b (Fin.last n) = -(b (Fin.last n) * parity (n+1)) :=
      parity_odd _ _ sx_sz
    rw [hb, smul_neg, neg_add]
  rw [energy, mul_smul_comm, smul_mul_assoc, ← mul_assoc (parity _), h,
    neg_mul, mul_assoc _ (parity _), h, mul_neg, neg_neg, mul_assoc]

private theorem block_intertwine (ha : 1-α = α*(1+e)) (u : Cube n → ℝ) (E : ℝ) :
    let M := (α^2/2) • (A e n * A e n) - E • (1 : Matrix (Cube n) (Cube n) ℝ)
    cast n (M *ᵥ u) = (energy (block n α) - (E : ℂ) • 1) *ᵥ cast n u := by
  dsimp only
  rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
  have h : ∀ v : Cube n → ℝ, cast n ((α^2/2) • v - E • u) =
      ((α^2/2 : ℝ) : ℂ) • cast n v - (E : ℂ) • cast n u := by
    intro v
    have eq : (α^2/2) • v - E • u = (fun y => α^2/2 * v y + -E * u y) := by
      funext y; simp [sub_eq_add_neg]
    rw [eq, cast_lin, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  rw [h, sub_mulVec, smul_mulVec, one_mulVec, energy, smul_mulVec, ← mulVec_mulVec,
    block_link ha, mulVec_smul, block_link ha, smul_smul, smul_smul]
  congr 2
  push_cast
  have hs : (sgn n : ℂ) * (sgn n : ℂ) = 1 := by exact_mod_cast sgn_sq n
  linear_combination -(α:ℂ)^2 / 2 * hs

theorem cut_attained (he : 0 < e) (ha : 1-α = α*(1+e)) (n : ℕ) :
    ∃ u : Cube n → ℝ, u ≠ 0 ∧ (α^2/2) * q (A e n) u = cutE α (n+1) * (u ⬝ᵥ u) := by
  let E := cutE α (n+1)
  let M := (α^2/2) • (A e n * A e n) - E • (1 : Matrix (Cube n) (Cube n) ℝ)
  have hm : M.det = 0 := by
    by_contra hn
    have sur : Function.Surjective (M *ᵥ ·) :=
      mulVec_surjective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
    obtain ⟨_,v,hv,ev⟩ := cut_bottom n α
    let F := energy (block n α) - (E : ℂ) • 1
    have hF : F *ᵥ v = 0 := by rw [show F = _ from rfl, sub_mulVec, smul_mulVec, one_mulVec, ev]; exact sub_self _
    have sym : Fᴴ = F := by simp [F, energy, block_herm]
    have orth (w : Bits (n+1) → ℂ) : star v ⬝ᵥ (F *ᵥ w) = 0 := by
      rw [dotProduct_mulVec, ← sym, ← star_mulVec, hF, star_zero, zero_dotProduct]
    apply hv
    apply star_injective
    rw [star_zero]
    refine separates n _ (fun u => ?_) (fun u => ?_)
    · obtain ⟨x,rfl⟩ := sur u
      rw [show cast n (M *ᵥ x) = F *ᵥ cast n x from block_intertwine ha x E, orth]
    · obtain ⟨x,rfl⟩ := sur u
      have comm : parity (n+1) * F = F * parity (n+1) := by
        rw [show F = _ from rfl, mul_sub, sub_mul, parity_commutes, mul_smul_comm, smul_mul_assoc,
          one_mul, mul_one]
      rw [show cast n (M *ᵥ x) = F *ᵥ cast n x from block_intertwine ha x E,
        mulVec_mulVec, comm, ← mulVec_mulVec, orth]
  obtain ⟨u,hu,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  have h := congrArg (fun w => u ⬝ᵥ w) eq
  dsimp [M, E] at h
  rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_zero,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hs : (A e n)ᵀ = A e n := by
    simp [A, (site he n).dsym, (site he n).tsym, L_symm]
  exact ⟨u,hu, by rw [q_eq hs]; exact sub_eq_zero.mp h⟩

end
end Theory.KitaevCut
