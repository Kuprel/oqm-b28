import InsetStrictStoreSupport

/-!
# Rounding down each nonzero coefficient costs at most one unit
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
noncomputable section

variable (d : Source) {n : ℕ}

theorem floor_first (i : Site n) :
    |firstValue (trial d n) eps i - real (front d (address i))| ≤ 1/2^160 := by
  cases i <;> simp only [firstValue,trial,address,front]
  case X => norm_num [real]
  all_goals apply round_bound (by decide)
  · unfold full;push_cast;ring
  · unfold eps full;push_cast;ring
  · unfold full;push_cast;ring
  · unfold eps;push_cast;ring
  · unfold eps twice;push_cast;ring

theorem floor_last (i : Site n) :
    |finalValue (trial d n) eps i - real (last d (address i))| ≤ 1/2^160 := by
  cases i <;> simp only [finalValue,trial,address,last]
  case C =>
    apply round_bound (by decide)
    unfold eps twice
    push_cast
    ring
  case F =>
    apply round_bound (by decide)
    unfold full
    push_cast
    ring
  all_goals norm_num [real]

theorem floor_R (i j : Fin n) :
    |1.0125 * full (trans d i j) - real (R d i j)| ≤ 1/2^160 := by
  unfold R
  apply round_bound (by decide)
  unfold full
  push_cast
  ring

theorem floor_L (i j : Fin n) :
    |1.0125*merge (trial d n) (.A i) (.A j) - real (L d i j)| ≤ 1/2^160 := by
  simp only [merge,edge,signed_T,L]
  split
  · exact floor_R d i j
  · apply round_bound (by decide)
    unfold full
    push_cast
    ring

theorem floor_K (i j : Fin n) :
    |1.0125*merge (trial d n) (.A i) (.B j) - real (K d i j)| ≤ 1/2^160 := by
  simp only [merge,edge,weighted_T,K]
  apply round_bound (by decide)
  split <;> unfold full eps <;> push_cast <;> ring

theorem floor_move (i j : Site n) :
    |1.0125*merge (trial d n) i j - real (entry d (address i) (address j))| ≤ 1/2^160 := by
  cases i <;> cases j <;> simp only [address,entry]
  · exact floor_L d _ _
  · exact floor_K d _ _
  all_goals simp only [merge,edge,Bool.not_false,Bool.not_true,add_T,zero_add,add_zero]
  case B.F =>
    rw [add_comm,add_T]
    exact floor_R d _ _
  case C.C => exact floor_R d _ _
  case F.F => exact floor_R d _ _
  case C.Y =>
    unfold cy
    apply round_bound (by decide)
    simp only [trial,twice]
    push_cast
    ring
  case C.X =>
    unfold cx
    apply round_bound (by decide)
    simp only [trial,full]
    push_cast
    ring
  case C.F =>
    unfold H
    apply round_bound (by decide)
    simp only [trial,full,eps]
    push_cast
    ring
  case Y.F =>
    unfold delay
    apply round_bound (by decide)
    simp only [trial,full]
    push_cast
    ring
  case X.F =>
    unfold delay
    apply round_bound (by decide)
    simp only [trial,full]
    push_cast
    ring
  all_goals norm_num [real]

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
