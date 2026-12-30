import BoundaryError

/-!
# Insert a site with a variable first coefficient

The remaining charge is fixed. At zero coupling one block is the old
chain. At the bulk coupling this is the next one-pin chain.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Boundary
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def insertSite (t r : ℝ) (n : ℕ) : Mat (n+1) :=
  P t (r/t) (arm t n) (T n)

theorem insert_eq (ht : 0 < t) (r : ℝ) (n : ℕ) :
    insertSite t r n =
      fromBlocks (arm t n) (r • 1) (r • 1) (-(arm t n) - (2:ℝ) • T n) := by
  rw [insertSite,P,div_mul_cancel₀ _ ht.ne']

theorem insert_end (ht : 0 < t) (n : ℕ) : insertSite t t n = arm t (n+1) := by
  rw [insertSite,div_self ht.ne',arm_succ]

theorem insert_good (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ) :
    ∃ v : Cube (n+1) → ℝ, ∃ s, Good (insertSite t r n) v s := by
  obtain ⟨J,hJ⟩ := has_site ht n
  rcases hr.eq_or_lt with hr|hr
  · subst r
    obtain ⟨u,s,hu⟩ := exists_arm ht n
    rw [insertSite,zero_div]
    change ∃ v : Cube n ⊕ Cube n → ℝ, ∃ s, Good (P t 0 (arm t n) (T n)) v s
    refine ⟨Sum.elim u 0,s,?_,?_,?_,fun v => ?_⟩
    · rintro (x|x)
      · exact hu.nonneg x
      · exact le_rfl
    · rw [dot_sum];simpa using hu.unit
    · rw [P,fromBlocks_mulVec]
      ext (x|x) <;> simp [hu.eig]
    · apply le_trans _ (q_start hJ v)
      rw [dot_sum]
      linarith only [hu.least (v ∘ Sum.inl),hu.least (v ∘ Sum.inr),
        mul_nonneg ht.le (dot_self_nonneg (v ∘ Sum.inr))]
  · have hh : 0 < r/t*t := by positivity
    exact exists_good (P_symm hJ _) (P_neg hJ hh.le) (P_conn hJ hh)

def state (t r : ℝ) (n : ℕ) : Cube (n+1) → ℝ :=
  if h : 0 < t ∧ 0 ≤ r then (insert_good h.1 h.2 n).choose else 0

def signed (t r : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < t ∧ 0 ≤ r then (insert_good h.1 h.2 n).choose_spec.choose else 0

theorem state_good (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ) :
    Good (insertSite t r n) (state t r n) (signed t r n) := by
  have h := And.intro ht hr
  rw [state,signed,dite_eq_left h,dite_eq_left h]
  exact (insert_good ht hr n).choose_spec.choose_spec

theorem state_positive (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    ∀ i, 0 < state t r n i := by
  have hJ := (has_site ht n).choose_spec
  have hh : 0 < r/t*t := by positivity
  exact (state_good ht hr.le n).pos (P_neg hJ hh.le) (P_conn hJ hh)

def inserted (t r : ℝ) (n : ℕ) := (signed t r n)^2

theorem inserted_zero (ht : 0 < t) (n : ℕ) : inserted t 0 n = total t n := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  have hv := state_good ht le_rfl n
  rw [insertSite,zero_div] at hv
  rw [inserted,total_eq ht hu,start_unique (has_site ht n).choose_spec ht hu hv]

theorem inserted_end (ht : 0 < t) (n : ℕ) : inserted t t n = total t (n+1) := by
  have h := state_good ht ht.le n
  rw [insert_end ht] at h
  exact (total_eq ht h).symm

theorem vary (ht : 0 < t) (a b : ℝ) (n : ℕ) :
    insertSite t b n = insertSite t a n + (b-a) • T (n+1) := by
  rw [insert_eq ht,insert_eq ht]
  rw [T]
  erw [fromBlocks_smul,fromBlocks_add]
  simp only [smul_zero,add_zero,sub_smul]
  rw [add_comm (a • (1 : Mat n)),sub_add_cancel]

end
end Theory.KitaevCut.Boundary
