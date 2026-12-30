import RenewalAdjacentForms

/-!
# A single charge pairing

Apart from a symmetric charge on the retained middle, all terms are
ordinary two-ended substitutions or center corrections.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {n : ℕ} {u v a : Series} {s σ : ℝ}

def localCharge (e s : ℝ) (z : Bool) (p q a b u v : Series) :=
  segment z p q (plus e a) b u v +
  s * segment z p q a (grade (charge e b)) u v +
  2 * s * rightBit z p q a (grade (toggle b)) u v -
  2 * leftBit z p q (lowEnd (grade a)) b u v +
  2 * segment true p q (highEnd (grade a)) (toggle b) u v

def insideCharge (e : ℝ) (z : Bool) (p q a b u v : Series) :=
  pair 1 (plus e (clip z (middleOf p q u))) (middleOf a b v)

theorem inside_charge (hv : Stops n v) (ha : Pure σ a) (e : ℝ) (z : Bool) (p q b u : Series) :
    along n v (grade a ⋆ᵣ plus e (clip z (middleOf p q u)) ⋆ᵣ b) =
      σ * insideCharge e z p q a b u v := by
  unfold Pure at ha
  rw [ha,Renewal.smul_mul,map_smul,smul_eq_mul,← middle_pair hv,insideCharge,
    pair_comm,along_one (hv.middleOf _ _)]

set_option maxHeartbeats 600000 in
theorem charge_entry (hu : Stops n u) (hv : Stops n v) (hs : Pure s v) (ha : Pure σ a)
    (e : ℝ) (z : Bool) (p q b : Series) :
    pair 1 (inserted z p q a b u) (plus e v) = localCharge e s z p q a b u v +
      σ * insideCharge e z p q a b u v := by
  rw [pair_plus hv,pair_comm,along_one hv,inserted,plus_three]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,← grade_endOne]
  rw [along_segment hv,inside_charge hv ha,grade_triplet hs,grade_triplet hs,
    along_segment hv,right_bit hu hv,left_bit hu hv,clip_at,_root_.mul_assoc,
    adjacent hv,localCharge]
  ring

theorem inside_zero (e : ℝ) (p q a b u v : Series) :
    insideCharge e true p q a b u v = 0 := by
  rw [insideCharge,clip_true,letter,plus,charge_smul,toggle_smul,charge_empty,toggle_empty]
  simp [pair,coord]

theorem inside_swap (hu : Stops n u) (e : ℝ) (z : Bool)
    (p q a b : Series) :
    insideCharge e z p q a b u v = insideCharge e z a b p q v u := by
  cases z
  · rw [insideCharge,insideCharge,clip_false,clip_false,pair_comm,
      pair_plus (hu.middleOf _ _)]
  · rw [inside_zero,inside_zero]

end
end Theory.KitaevCut.Renewal.Ends
