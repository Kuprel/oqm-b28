import BoundaryInsert

/-!
# The first bond of a chain with a variable boundary coefficient

The observable is the expectation of the permutation that flips the
first two free bits when both are present.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Boundary
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem insert_symm (ht : 0 < t) (r : ℝ) (n : ℕ) :
    (insertSite t r n)ᵀ = insertSite t r n :=
  P_symm (has_site ht n).choose_spec _

theorem endpoint (ht : 0 < t) (n : ℕ) :
    Site t (arm t (n+1)) (T (n+1)) (J (n+1)) := by
  rw [arm_succ,T,J]
  exact (has_site ht n).choose_spec.step ht

theorem signed_mono (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    signed t a n ≤ signed t b n := by
  rcases hab.eq_or_lt with h|h
  · exact le_of_eq (by rw [h])
  have hb := ha.trans_lt h
  have hu := state_good ht ha n
  have hv := state_good ht hb.le n
  have hp := state_positive ht hb n
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu.ne
  have pos : 0 < state t a n ⬝ᵥ state t b n :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hu.nonneg j) (hp j).le)
      ⟨i,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hu.nonneg i) (Ne.symm hi)) (hp i)⟩
  have nn : 0 ≤ state t a n ⬝ᵥ (T (n+1) *ᵥ state t b n) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hu.nonneg x)
      (Finset.sum_nonneg fun y _ => mul_nonneg ((endpoint ht n).tpos x y) (hv.nonneg y))
  have eq := congrArg (fun w => state t a n ⬝ᵥ w) hv.eig
  rw [vary ht a b,add_mulVec,smul_mulVec,dotProduct_add,symm_dot (insert_symm ht a n),
    hu.eig,dotProduct_smul,smul_dotProduct,dotProduct_smul] at eq
  simp only [smul_eq_mul] at eq
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [eq,mul_nonneg (sub_nonneg.mpr hab) nn]

theorem signed_pos (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ) : 0 < signed t r n := by
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  have hv := state_good ht le_rfl n
  rw [insertSite,zero_div] at hv
  have eq := start_unique (has_site ht n).choose_spec ht hu hv
  exact ((ht.trans_le (signed_lower ht hu)).trans_eq eq).trans_le (signed_mono ht le_rfl hr n)

theorem inserted_mono (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    inserted t a n ≤ inserted t b n :=
  pow_le_pow_left₀ (signed_pos ht ha n).le (signed_mono ht ha hab n) _

theorem insert_anti (ht : 0 < t) (r : ℝ) (n : ℕ) :
    insertSite t r n * T (n+1) + T (n+1) * insertSite t r n =
      (2:ℝ) • (r • (1 : Mat (n+1)) - J (n+1)) := by
  have hs := endpoint ht n
  rw [vary ht t r,insert_end ht,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hs.tsq,
    add_add_add_comm,hs.anti]
  module

def bond (t r : ℝ) (n : ℕ) : ℝ :=
  state t r n ⬝ᵥ (J (n+1) *ᵥ state t r n)

def deficit (t r : ℝ) (n : ℕ) : ℝ := r - bond t r n

theorem deficit_eq (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ) :
    deficit t r n = signed t r n * (state t r n ⬝ᵥ (T (n+1) *ᵥ state t r n)) := by
  have hu := state_good ht hr n
  have e := congrArg (fun M => state t r n ⬝ᵥ (M *ᵥ state t r n)) (insert_anti ht r n)
  simp only [add_mulVec,← mulVec_mulVec,dotProduct_add,smul_mulVec,sub_mulVec,
    one_mulVec,dotProduct_smul,dotProduct_sub,smul_eq_mul,hu.unit] at e
  rw [symm_dot (insert_symm ht r n),hu.eig,smul_dotProduct,mulVec_smul,
    dotProduct_smul,smul_eq_mul] at e
  unfold deficit bond
  linarith only [e]

theorem deficit_bounds (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ deficit t r n ∧ deficit t r n ≤ r := by
  have hu := state_good ht hr n
  have hs := endpoint ht n
  constructor
  · rw [deficit_eq ht hr]
    exact mul_nonneg (signed_pos ht hr n).le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hu.nonneg i) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hs.tpos i j) (hu.nonneg j)))
  · exact sub_le_self _ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hu.nonneg i) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hs.jpos i j) (hu.nonneg j)))


theorem trial (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    inserted t b n ≤ inserted t a n + 2*(b-a)*deficit t a n + (b-a)^2 := by
  have hu := state_good ht ha n
  have hv := state_good ht hb n
  have hs := endpoint ht n
  have h := hv.least (state t a n)
  rw [q,hu.unit,mul_one,vary ht a b,add_mulVec,smul_mulVec,hu.eig] at h
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,unit_image hs.tsym hs.tsq,hu.unit] at h
  rw [dotProduct_comm (T (n+1) *ᵥ state t a n)] at h
  rw [inserted,inserted,deficit_eq ht ha]
  linarith only [h]

theorem deficit_sq (ht : 0 < t) (hr : 0 ≤ r) (hrt : r ≤ t) (n : ℕ) :
    deficit t r n ^ 2 ≤ total t (n+1) - total t n := by
  obtain ⟨_,hle⟩ := deficit_bounds ht hr n
  have ha := sub_nonneg.mpr hle
  have h := trial ht hr ha n
  have hi := inserted_mono ht le_rfl ha n
  have he := inserted_mono ht hr hrt n
  rw [inserted_zero ht] at hi
  rw [inserted_end ht] at he
  linarith only [hi,h,he]

end
end Theory.KitaevCut.Boundary
