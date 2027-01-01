import PowerWordsBlocks

/-! A strict sign on a weighted sum can be witnessed by one finite word. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PowerWords
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

def op (A B : Mat n) (b : Bool) : Mat n := if b then B else A

noncomputable def applyWord (A B : Mat n) (v : V n) : List Bool → V n
  | [] => v
  | b::l => applyWord A B (op A B b *ᵥ v) l

theorem extract {A B : Mat n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (j : ℕ) (u v : V n)
    (h : u ⬝ᵥ (((a • A + b • B)^j) *ᵥ v) < 0) :
    ∃ l : List Bool, l.length = j ∧ u ⬝ᵥ applyWord A B v l < 0 := by
  induction j generalizing v with
  | zero => exact ⟨[],rfl,by simpa [applyWord] using h⟩
  | succ j ih =>
    rw [pow_succ,← mulVec_mulVec,add_mulVec,smul_mulVec,smul_mulVec,
      mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,dotProduct_smul,
      dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
    by_cases s : u ⬝ᵥ (((a • A + b • B)^j) *ᵥ (A *ᵥ v)) < 0
    · obtain ⟨l,hl,e⟩ := ih _ s
      exact ⟨false::l,by simp [hl],e⟩
    · have e : u ⬝ᵥ (((a • A + b • B)^j) *ᵥ (B *ᵥ v)) < 0 :=
        lt_of_not_ge fun g => h.not_ge (add_nonneg (mul_nonneg ha (not_lt.mp s)) (mul_nonneg hb g))
      obtain ⟨l,hl,e'⟩ := ih _ e
      exact ⟨true::l,by simp [hl],e'⟩

def badPair (A B : Mat n) (v w : V n) (i j k : ℕ) : Prop :=
  ∃ l r : List Bool, l.length = j ∧ r.length = k ∧
    applyWord A B v l ⬝ᵥ (skip n i *ᵥ applyWord A B w r) < 0

theorem choose {A B : Mat n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (v w : V n) (i j k : ℕ)
    (h : ((a • A + b • B)^j *ᵥ v) ⬝ᵥ (skip n i *ᵥ ((a • A + b • B)^k *ᵥ w)) < 0) :
    badPair A B v w i j k := by
  rw [dotProduct_comm] at h
  obtain ⟨l,hl,neg⟩ := extract ha hb j _ _ h
  rw [dotProduct_comm,symm_dot (skip_symm _ _)] at neg
  obtain ⟨r,hr,done⟩ := extract ha hb k _ _ neg
  exact ⟨l,r,hl,hr,by rw [symm_dot (skip_symm _ _)]; exact done⟩

end
end Theory.KitaevCut.PowerWords
