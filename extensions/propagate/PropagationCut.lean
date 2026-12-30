import PropagationStrip

/-!
# The remaining operator acts only on the tail

The free scalar includes the ground energy shift. Its sign plays no role.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def rest (t r : ℝ) (n m : ℕ) (a : ℝ) : Mat n :=
  charge t r n * charge t r n + strip t r n m + a • 1

theorem rest_step (ht : 0 < t) (r a : ℝ) (m : ℕ) (hn : 0 < n) :
    rest t r (n+1) (m+1) a = dup (rest t t n m (a+(r^2+4*(1+t)))) := by
  rw [rest,strip,← add_assoc,peel ht r hn,rest,dup_add,dup_add,dup_scale,dup_one,add_smul]
  module

theorem rest_tr (ht : 0 < t) (r a : ℝ) (hm : m < n) :
    (rest t r n m a)ᵀ = rest t r n m a := by
  induction m generalizing n r a with
  | zero =>
    rw [rest,strip_zero,add_zero,transpose_add,transpose_mul,
      charge_tr ht,transpose_smul,transpose_one]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => rw [rest_step ht r a m (by omega),dup_tr,ih _ _ (by omega)]

theorem rest_neg (ht : 0 < t) (hr : 0 ≤ r) (a : ℝ) (hm : m < n) :
    Neg (rest t r n m a) := by
  induction m generalizing n r a with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have h := P_neg (has_site ht n).choose_spec
      (show 0 ≤ r/t*t by positivity)
    intro x y hne
    rw [rest,strip_zero,add_zero,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hne,
      smul_zero,add_zero]
    exact h x y hne
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rest_step ht r a m (by omega)]
      have f := ih ht.le (a+(r^2+4*(1+t))) (Nat.lt_of_succ_lt_succ hm)
      rintro (x|x) (y|y) h
      · exact f x y (by intro e;subst y;contradiction)
      · exact le_rfl
      · exact le_rfl
      · exact f x y (by intro e;subst y;contradiction)

theorem rest_comm (ht : 0 < t) (r a : ℝ) (hi : i < m) (hm : m < n) :
    rest t r n m a * bit n i = bit n i * rest t r n m a := by
  induction m generalizing n i r a with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rest_step ht r a m (by omega)]
      cases i with
      | zero => exact (dup_front _).symm
      | succ i => rw [bit,← dup_mul,← dup_mul,ih _ _ (by omega) (by omega)]

theorem rest_ground {u : Cube n → ℝ} (hu : Good (charge t r n) u s) (m : ℕ) :
    rest t r n m (-(s^2)) *ᵥ u = strip t r n m *ᵥ u := by
  rw [rest,add_mulVec,add_mulVec,hu.sq,smul_mulVec,one_mulVec,neg_smul]
  abel

theorem rest_bit (ht : 0 < t) {u : Cube n → ℝ} (hu : Good (charge t r n) u s)
    (hi : i < m) (hm : m < n) :
    rest t r n m (-(s^2)) *ᵥ (bit n i *ᵥ u) =
      bit n i *ᵥ (strip t r n m *ᵥ u) := by
  rw [mulVec_mulVec,rest_comm ht r _ hi hm,← mulVec_mulVec,rest_ground hu]

end
end Theory.KitaevCut.Propagation
