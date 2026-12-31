import ReturnKernel

/-!
# Exchanging a free endpoint for a singly occupied endpoint

The exchange acts on the full register and commutes with the walk.
No claim about positivity of the exchange matrix is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def exchange (α : ℝ) (n : ℕ) : Register (n+3) :=
  charge (n+3) α * dual (n+3)

def fromAll (s : ℝ) (n k : ℕ) : Config n → ℝ := (kernel s n)^k *ᵥ fun _ => 1

def fromOne (s : ℝ) (n k : ℕ) : Config n → ℝ := (kernel s n)^k *ᵥ singles n

def back (s : ℝ) (n k : ℕ) : ℝ := ∑ i, fromOne s n k (point i)

theorem sum_fromAll (s : ℝ) (n k : ℕ) : ∑ w, fromAll s n k w = paths s n k := by
  simp [fromAll,paths,total,mulVec,dotProduct]

theorem exchange_commute (n k : ℕ) (α : ℝ) :
    Commute (exchange α n) ((step α n)^k) := by
  have h : Commute (charge (n+3) α) (dual (n+3)) := commutes (by omega) α
  have e : Commute (exchange α n) (charge (n+3) α) :=
    (Commute.refl _).mul_left h.symm
  apply Commute.pow_right
  exact (((e.pow_right 2).smul_right (1/2:ℂ)).sub_right
    ((Commute.one_right _).smul_right _)).smul_right _

theorem exchange_all (n : ℕ) (α : ℝ) :
    exchange α n *ᵥ dress (fun _ : Config n => 1) =
      (2:ℂ)^(n+2) • (((1-2*α : ℝ) : ℂ) • dress (singles n)) := by
  rw [← vacuum_dual,exchange,← mulVec_mulVec,
    mulVec_mulVec _ (dual (n+3)) (dual (n+3)),dual_square,smul_mulVec,
    one_mulVec,mulVec_smul,vacuum_charge]
  rfl

theorem exchange_paths (ha : α ∈ Ioc (0:ℝ) (1/2)) (n k : ℕ) :
    exchange α n *ᵥ dress (fromAll (parameter α) n k) =
      (2:ℂ)^(n+2) • (((1-2*α : ℝ) : ℂ) • dress (fromOne (parameter α) n k)) := by
  rw [fromAll,← power_dress ha,mulVec_mulVec,(exchange_commute n k α).eq,
    ← mulVec_mulVec,exchange_all,mulVec_smul,mulVec_smul,power_dress ha]
  rfl

theorem exchange_charge (v : Bits (n+3) → ℂ) (α : ℝ) :
    charge (n+3) α *ᵥ (exchange α n *ᵥ v) =
      (2:ℂ) • (dual (n+3) *ᵥ (hamiltonian (n+3) α *ᵥ v)) := by
  rw [exchange,hamiltonian,pow_two,mulVec_mulVec,
    smul_mulVec,mulVec_smul,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,
    one_smul,mulVec_mulVec]
  rw [commutes (show 2 < n+3 by omega),← mul_assoc,
    commutes (show 2 < n+3 by omega),mul_assoc]

theorem exchange_total (ha : α ∈ Ioc (0:ℝ) (1/2)) (n k : ℕ) :
    2 * (dual (n+3) *ᵥ (hamiltonian (n+3) α *ᵥ
      dress (fromAll (parameter α) n k))) (vac n) =
    (((2:ℝ)^(n+2) * (1-2*α)^2 * back (parameter α) n k : ℝ) : ℂ) := by
  have h := congrFun (exchange_charge (dress (fromAll (parameter α) n k)) α).symm (vac n)
  rw [exchange_paths ha,mulVec_smul,mulVec_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    charge_total] at h
  simp only [smul_eq_mul] at h
  rw [h,back]
  push_cast
  ring

end
end Theory.KitaevPauli.Ring.Returns
