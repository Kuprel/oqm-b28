import ModalBand

/-!
# Placing one rational sample inside the persistent interval
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

theorem sample_grid (hs : 0 < s) (ht : s < t) (ht' : t < 1/5) (hd : 0 < δ) :
    ∃ B : ℕ, ∀ b : ℕ, B ≤ b → ∃ i : ℕ, 0 < i ∧ 5*i < b ∧ 1 < δ*b ∧
      s*(b:ℝ) < i ∧ (i:ℝ) < t*b := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max (1/(t-s)) (1/δ))
  refine ⟨B,fun b hb => ?_⟩
  have he := hB.trans_le (show (B:ℝ) ≤ b by exact_mod_cast hb)
  have hh := (div_lt_iff₀ (sub_pos.mpr ht)).mp (max_lt_iff.mp he).1
  have hu := (div_lt_iff₀ hd).mp (max_lt_iff.mp he).2
  let i := ⌊s*b⌋₊+1
  have hi : s*b < (i:ℝ) := by
    simpa only [i,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (s*(b:ℝ))
  have hg : (i:ℝ) ≤ s*b+1 := by
    unfold i
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (show 0 ≤ s*b by positivity)) le_rfl
  have hl : (i:ℝ) < t*b := by linarith only [hh,hg]
  have hq : 5*(i:ℝ) < b := by
    linarith only [hl,mul_le_mul_of_nonneg_right ht'.le (Nat.cast_nonneg (α:=ℝ) b)]
  exact ⟨i,by unfold i;omega,by exact_mod_cast hq,by linarith only [hu],hi,hl⟩

def sample (n i b : ℕ) := i*steps n/b

theorem sample_mem {b : ℕ} (hp : 0 < b)
    (hs : s*(b:ℝ) < i) (ht : (i:ℝ) < t*b) :
    ∀ᶠ n : ℕ in atTop, (sample n i b:ℝ) ∈ Icc (s*steps n) (t*steps n) := by
  have h1 : (0:ℝ) < b := by exact_mod_cast hp
  have h2 : 0 < (i-s*(b:ℝ))/b := div_pos (sub_pos.mpr hs) h1
  filter_upwards [large h2] with n hn
  have hv : 1 < ((i:ℝ)-s*b)/b*steps n := by
    have hg : (3:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ n+3 by omega)
    linarith only [hg,hn]
  have hl : (sample n i b:ℝ)*b ≤ (i:ℝ)*steps n :=
    by exact_mod_cast Nat.div_mul_le_self (i*steps n) b
  have he : (i:ℝ)*steps n < ((sample n i b:ℝ)+1)*b := by
    exact_mod_cast (show i*steps n < (i*steps n/b+1)*b from
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _))
  rw [div_mul_eq_mul_div,lt_div_iff₀ h1] at hv
  constructor
  · apply le_of_mul_le_mul_right _ h1
    linarith only [hv,he]
  · apply le_of_mul_le_mul_right _ h1
    linarith only [hl,mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) (steps n))]

end
end Theory.KitaevPauli.Ring.Modal
