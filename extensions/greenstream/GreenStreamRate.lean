import GreenStreamColumn

/-!
# Trading the size of the ring for fewer inverse steps
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenStream
open UnsolvedTargets Single GreenRows GreenPower GreenHalf
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {m k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

variable {d r : ℕ}

def Enough (n k d r : ℕ) : Prop := n+3 ≤ d*k ∧ r*2^d ≤ n+3

theorem bound (ha : a ∈ Ioo (0:ℝ) (1/2)) (h : Enough n k d r)
    (hs : 1 ≤ score n k a) : (r:ℝ) * densityE a ≤ 10 := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    intro he
    have ht := h.1
    rw [he,mul_zero] at ht
    omega)
  have hr : ringE a n ≤ (2:ℝ)^d := by
    apply finite_upper ha (by positivity) _ hs hk
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) h.1
  have hN : (r:ℝ)*2^d ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast h.2
  have he := Ioo_subset_Icc_self ha
  have h1 := mul_le_mul_of_nonneg_right hN (density_nonneg he)
  have h2 := (abs_le.mp (KitaevLimit.ring_error he n)).1
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^d by positivity)
  linarith only [h1,h2,hr,one_le_pow₀ (n := d) (show (1:ℝ) ≤ 2 by norm_num)]

theorem zero (ha : a ∈ Ioo (0:ℝ) (1/2))
    (h : ∀ r, ∃ n k d, Enough n k d r ∧ 1 ≤ score n k a) : densityE a = 0 := by
  by_contra hn
  have hd := lt_of_le_of_ne (density_nonneg (Ioo_subset_Icc_self ha)) (Ne.symm hn)
  obtain ⟨r,hr⟩ := exists_nat_gt (10/densityE a)
  obtain ⟨n,k,d,hs,ht⟩ := h r
  exact ((div_lt_iff₀ hd).mp hr).not_ge (bound ha hs ht)

theorem schedule (hd : 0 < d) (hr : r*2^d ≤ n+3) :
    Enough n ((n+3+d-1)/d) d r := by
  have hm := Nat.mod_lt (n+3+d-1) hd
  have hx := Nat.mod_add_div (n+3+d-1) d
  exact ⟨by omega,hr⟩

theorem shorter_iff (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    densityE a = 0 ↔ ∀ d : ℕ, 2 ≤ d → 1 ≤ score (d*2^d-3) (2^d) a := by
  constructor
  · intro hz d _
    exact (one_le_pow₀ (show (1:ℝ) ≤ 4/3 by norm_num)).trans (large_score ha hz _ _)
  intro h
  apply zero ha
  intro r
  let d := r+2
  have hd : 2 ≤ d := by omega
  have he : 3 ≤ d*2^d := by
    have hu : 2^2 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) hd
    exact le_trans (by norm_num : 3 ≤ (2:ℕ)*2^2) (Nat.mul_le_mul hd hu)
  refine ⟨_,_,d,?_,h d hd⟩
  rw [Enough,Nat.sub_add_cancel he]
  exact ⟨le_rfl,Nat.mul_le_mul_right _ (by omega)⟩

end
end Theory.KitaevPauli.Ring.GreenStream
