import TrailIterate

/-!
# Positive tests away from singleton configurations
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def test (α b : ℝ) (n k : ℕ) := singles n + mask (Hit.first α b n k)

theorem test_lower (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 1 ≤ b) (hk : n+3 ≤ k)
    (u : Config n) : ticket α n ≤ test α b n k u := by
  have h := (fare ha u).trans (amount_mono ha n hk u)
  exact le_trans h (add_le_add_right (mask_order (first_scale ha zero_le_one hb n k))
    (singles n) u)

theorem test_point (α b : ℝ) (k : ℕ) (i : Fin (n+3)) : test α b n k (point i) = 1 := by
  simp [test,mask_point,single_point]

theorem step_point (hb : 0 < b) (α : ℝ) (k : ℕ) (i : Fin (n+3)) :
    Hit.step α (test α b n k) (point i) = (1 / b) * f α b n (k+1) := by
  rw [← first_point α b i,Hit.first,test,Pi.smul_apply,smul_eq_mul]
  field_simp

theorem step_off (hb : 0 < b) (hu : singles n u = 0) (α : ℝ) (k : ℕ) :
    Hit.step α (test α b n k) u = 1 / b * test α b n k u + b^k * inside α n k u := by
  have h := congrFun (first_piece α b n k) u
  conv at h => lhs;rw [Hit.first]
  rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  simp only [test,inside,Pi.add_apply,hu,mask,zero_ne_one,ite_false,zero_add]
  rw [pow_succ] at h
  field_simp
  linarith only [h]

theorem potential (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 1 ≤ b) (h : b*rate α n < 1)
    (hy : 1/b < y) :
    ∃ k : ℕ, (∀ u, 0 < test α b n k u) ∧
      ∀ u, singles n u = 0 → Hit.step α (test α b n k) u ≤ y * test α b n k u := by
  have hp := zero_lt_one.trans_le hb
  have hn := mul_nonneg hp.le (rate_mem ha n).1
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hn h).const_mul (2*α)
  rw [mul_zero] at ht
  have hl := mul_pos (sub_pos.mpr hy) (ticket_pos ha n)
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop (n+3)).and (ht.eventually (gt_mem_nhds hl))).exists
  refine ⟨k,fun u => (ticket_pos ha n).trans_le (test_lower ha hb hk u), fun u hu => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (coordinate ha u k) (pow_nonneg hp.le k)
  rw [mul_left_comm,← mul_pow] at hh
  have h1 := hh.trans ((le_of_lt he).trans (mul_le_mul_of_nonneg_left
    (test_lower ha hb hk u) (sub_pos.mpr hy).le))
  rw [step_off hp hu]
  linarith only [h1]

end
end Theory.KitaevPauli.Ring.Trail
