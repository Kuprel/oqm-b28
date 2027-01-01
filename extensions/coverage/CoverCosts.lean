import CoverHeads

/-!
# Each site contributes between two and eight times the original pairing
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def signBit (n : ℕ) : Mat (n+1) :=
  (fromBlocks (1 : Mat n) 0 0 (-(1 : Mat n)) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

theorem Preserves.scale {A : Mat n} (h : Preserves A) (ha : 0 ≤ a) :
    Preserves (a • A) := by
  intro v hv
  rw [smul_mulVec]
  exact (h _ hv).scale ha

theorem sign_stable (n : ℕ) : Preserves (signBit n) := by
  intro v hv
  have h := block_pair (1 : Mat n) 0 0 (-(1 : Mat n)) v
  simp only [zero_mulVec,add_zero,zero_add,neg_mulVec,one_mulVec] at h
  change kept (signBit n *ᵥ v) = _ ∧ added (signBit n *ᵥ v) = _ at h
  obtain ⟨p,q⟩ := (split_iff _).mp hv
  rw [split_iff,h.1,h.2,← sub_eq_add_neg,sub_neg_eq_add]
  exact ⟨q,p⟩

theorem keep_stable (n : ℕ) : Preserves ((1 : Mat n) - J n) := by
  intro v hv
  rw [sub_mulVec,one_mulVec]
  exact hv.double.2

theorem still_cost (n : ℕ) : Budget (still n) 1 := by
  have h := site (by norm_num : (0:ℝ)<1) n
  have g := (allowed_one n).pos
  refine ⟨still_allowed n,?_,?_⟩
  · refine ⟨(2:ℝ) • signBit n,(sign_stable n).scale (by norm_num),?_⟩
    intro i j
    rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply]
    rw [← twin_one n]
    cases i <;> cases j
    · rename_i p q
      change 2 * (1 : Mat n) p q ≤ 4 * (1 : Mat n) p q - 2*1*(1 : Mat n) p q
      linarith
    · norm_num [twin,signBit,still]
    · norm_num [twin,signBit,still]
    · rename_i p q
      change 2 * (-(1 : Mat n) p q) ≤ 4 * J n p q - 2*1*(1 : Mat n) p q
      linarith only [h.jpos p q]
  · refine ⟨(4:ℝ) • twin ((1 : Mat n) - J n),(keep_stable n).up.scale (by norm_num),?_⟩
    intro i j
    rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply]
    rw [← twin_one n]
    cases i <;> cases j
    · rename_i p q
      change 4*((1 : Mat n) p q-J n p q) ≤ 8*1*(1 : Mat n) p q-4*(1 : Mat n) p q
      linarith only [h.jpos p q]
    · norm_num [twin,still]
    · norm_num [twin,still]
    · rename_i p q
      change 4*((1 : Mat n) p q-J n p q) ≤ 8*1*(1 : Mat n) p q-4*J n p q
      linarith only [g p q]

theorem active_cost (n : ℕ) : Budget (active n) 1 := by
  have h := site (by norm_num : (0:ℝ)<1) n
  have g := (allowed_one n).pos
  refine ⟨active_allowed n,?_,?_⟩
  · refine ⟨(2:ℝ) • signBit n,(sign_stable n).scale (by norm_num),?_⟩
    intro i j
    rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply]
    rw [← twin_one n]
    cases i <;> cases j
    · rename_i p q
      change 2 * (1 : Mat n) p q ≤ 4 * (1 : Mat n) p q - 2*1*(1 : Mat n) p q
      linarith
    · rename_i p q
      change 2 * 0 ≤ 2 * T n p q - 2 * 1 * 0
      linarith only [h.tpos p q]
    · rename_i p q
      change 2 * 0 ≤ 2 * T n p q - 2 * 1 * 0
      linarith only [h.tpos p q]
    · rename_i p q
      change 2 * (-(1 : Mat n) p q) ≤ 0 - 2*1*(1 : Mat n) p q
      linarith
  · refine ⟨(2:ℝ) • ((1 : Mat (n+1)) - J (n+1)),(keep_stable _).scale (by norm_num),?_⟩
    intro i j
    rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply]
    rw [← twin_one n]
    cases i <;> cases j
    · rename_i p q
      change 2*((1 : Mat n) p q-0) ≤ 8*1*(1 : Mat n) p q-4*(1 : Mat n) p q
      linarith only [g p q]
    · rename_i p q
      change 2*(0-T n p q) ≤ 8*1*0 - 2*T n p q
      linarith
    · rename_i p q
      change 2*(0-T n p q) ≤ 8*1*0 - 2*T n p q
      linarith
    · rename_i p q
      change 2*((1 : Mat n) p q-0) ≤ 8*1*(1 : Mat n) p q-0
      linarith only [g p q]

end
end Theory.KitaevCut.Cover
