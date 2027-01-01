import OddsRational

/-!
# Two positivity tests and a block diagonal lift
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def twin (A : Mat n) : Mat (n+1) :=
  (fromBlocks A 0 0 A : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

def Positive (A : Mat n) := ∀ i j, 0 ≤ A i j
def Preserves (A : Mat n) := ∀ v, Fourier v → Fourier (A *ᵥ v)

structure Allowed (A : Mat n) : Prop where
  pos : Positive A
  stable : Preserves A
  sym : Aᵀ = A

variable {A B : Mat n} {u v : Vec n}

theorem twin_add (A B : Mat n) : twin (A+B) = twin A + twin B := by
  have h := fromBlocks_add A (0 : Mat n) 0 A B 0 0 B
  rw [add_zero] at h
  exact h.symm

theorem twin_sub (A B : Mat n) : twin (A-B) = twin A - twin B := by
  rw [eq_sub_iff_add_eq,← twin_add,sub_add_cancel]

theorem twin_smul (a : ℝ) (A : Mat n) : twin (a • A) = a • twin A := by
  have h := fromBlocks_smul a A (0 : Mat n) 0 A
  rw [smul_zero] at h
  exact h.symm

theorem twin_one (n : ℕ) : twin (1 : Mat n) = 1 := fromBlocks_one

theorem twin_zero (n : ℕ) : twin (0 : Mat n) = 0 := by
  ext i j;cases i <;> cases j <;> rfl

theorem twin_act (A : Mat n) (v : Vec (n+1)) :
    kept (twin A *ᵥ v) = A *ᵥ kept v ∧ added (twin A *ᵥ v) = A *ᵥ added v := by
  have h := block_pair A 0 0 A v
  simp only [zero_mulVec,add_zero,zero_add] at h
  exact h

theorem Positive.up (ha : Positive A) : Positive (twin A) := by
  intro i j
  cases i <;> cases j
  · exact ha _ _
  · exact le_rfl
  · exact le_rfl
  · exact ha _ _

theorem Preserves.up (ha : Preserves A) : Preserves (twin A) := by
  intro v hv
  obtain ⟨h,g⟩ := (split_iff _).mp hv
  rw [split_iff,(twin_act _ _).1,(twin_act _ _).2,← mulVec_add,← mulVec_sub]
  exact ⟨ha _ h,ha _ g⟩

theorem Allowed.up (ha : Allowed A) : Allowed (twin A) := by
  refine ⟨ha.pos.up,ha.stable.up,?_⟩
  ext i j
  have hs : ∀ p q, A q p = A p q := fun p q => congrFun (congrFun ha.sym p) q
  cases i <;> cases j
  · exact hs _ _
  · rfl
  · rfl
  · exact hs _ _

theorem Allowed.plus (ha : Allowed A) (hb : Allowed B) : Allowed (A+B) := by
  refine ⟨fun i j => add_nonneg (ha.pos i j) (hb.pos i j),?_,?_⟩
  · intro v hv
    rw [add_mulVec]
    exact (ha.stable v hv).add (hb.stable v hv)
  · rw [transpose_add,ha.sym,hb.sym]

theorem Positive.vector (ha : Positive A) (hu : ∀ i, 0 ≤ u i) (i : Cube n) :
    0 ≤ (A *ᵥ u) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (hu j)

theorem Allowed.cone (ha : Allowed A) (hu : Cone u) : Cone (A *ᵥ u) :=
  ⟨ha.pos.vector hu.1,ha.stable u hu.2⟩

theorem allowed_zero (n : ℕ) : Allowed (0 : Mat n) := by
  refine ⟨fun _ _ => le_rfl,?_,transpose_zero⟩
  intro v _
  rw [zero_mulVec]
  exact Shade.nil _

theorem allowed_one (n : ℕ) : Allowed (1 : Mat n) := by
  refine ⟨?_,?_,transpose_one⟩
  · intro i j
    simp only [Matrix.one_apply]
    split <;> norm_num
  · intro v hv
    rwa [one_mulVec]

end
end Theory.KitaevCut.Cover
