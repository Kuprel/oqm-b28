import WalshRare

/-!
# A sufficient comparison involving only four positive overlaps
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem dominates {u : Vec n} {v : Vec (n+1)}
    (ht : 0 < t) (hr : 0 < r) (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (hK : 0 ≤ K) (hg : doubleFlip u v ≤ K*boundary u v) :
    r / (1+2*K) ≤ ratio r u v := by
  have hc : 0 < 1+2*K := by positivity
  have hA := reference_pos ht hr hu hv
  have hb := boundary_pos ht hr hu hv
  have hd := abs_nonneg (2*doubleFlip u v - r*reference u v)
  have hn := neg_le_abs (2*doubleFlip u v - r*reference u v)
  rw [ratio,div_le_div_iff₀ hc hA,discrepancy]
  linarith only [hb,hg,hn,mul_nonneg hK hd]

theorem consequence {u : Vec n} {v : Vec (n+1)} (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (h : reference u v ≤ K*boundary u v) :
    doubleFlip u v ≤ K*boundary u v :=
  le_trans ((dotProduct_comm _ _).trans_le (((added_below hr hv).head.main ht hu).trans_eq
      (dotProduct_comm _ _))) h

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem single_of_doubleFlip (hK : 0 ≤ K)
    (test : ∀ᶠ n in atTop, ∀ (t r : ℝ) (u : Vec n) (v : Vec (n+1)),
      0 < t → t < r → Good (D t n) u 0 → Good (D r (n+1)) v 0 →
        doubleFlip u v ≤ K*boundary u v) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply (single_iff_no_chain hp).mpr
  rintro ⟨k,w,h⟩
  obtain ⟨v,hv⟩ := h.unit_vectors
  have h0 := (h.root 0).1
  have hc : 0 < w 0/(1+2*K) := by positivity
  have hs := sum_ratio h (fun j => (hv j).1)
  have hu : ∀ᶠ j in atTop, w 0/(1+2*K) ≤ ratio (w (j+1)) (v j) (v (j+1)) := by
    have ht : Tendsto (fun j => k+j) atTop atTop :=
      tendsto_atTop_mono (f := fun j => j) (fun j => Nat.le_add_left j k) tendsto_id
    filter_upwards [ht.eventually test] with j hj
    exact le_trans (div_le_div_of_nonneg_right (h.grows.monotone (Nat.zero_le (j+1))) (by positivity))
      (dominates (h.root j).1 (h.root (j+1)).1 (hv j).1 (hv (j+1)).1 hK
        (hj _ _ _ _ (h.root j).1 (h.grows j.lt_succ_self) (hv j).1 (hv (j+1)).1))
  apply not_summable_shift k
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hu
  apply (summable_nat_add_iff J).mp
  have hm := (summable_nat_add_iff J).mpr (hs.mul_left (1/(w 0/(1+2*K))))
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_ hm
  intro j
  have hj := hJ (j+J) (Nat.le_add_left J j)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by rwa [one_div,inv_mul_eq_div,one_le_div hc]) (by positivity)

theorem single_of_reference (hK : 0 ≤ K)
    (test : ∀ᶠ n in atTop, ∀ (t r : ℝ) (u : Vec n) (v : Vec (n+1)),
      0 < t → t < r → Good (D t n) u 0 → Good (D r (n+1)) v 0 →
        reference u v ≤ K*boundary u v) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_doubleFlip hp hK
  filter_upwards [test] with n hn
  intro t r u v ht htr hu hv
  exact consequence ht (ht.trans htr) hu hv (hn _ _ _ _ ht htr hu hv)

end
end Theory.KitaevCut.Walsh
