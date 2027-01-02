import LightWalkFlux
import LightWalkWalk

/-! A difference of two nonnegative walk sums, valid for arbitrary length. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

theorem swap_compl (S : Mask n) (v : Site n) :
    swapBit Sᶜ v = (swapBit S v)ᶜ := by
  ext i
  by_cases h : v ∈ S <;> by_cases he : i = v <;> simp [swapBit,h,he]

theorem hit_compl (S : Mask n) (v : Site n) : hit Sᶜ v = hit S v := by
  simp only [hit,Finset.mem_compl,not_iff_not]

theorem weight_compl (a : ℝ) (S : Mask n) (v : Site n) : weight a Sᶜ v = weight a S v := by
  simp only [weight,hit_compl]

theorem motion_compl (S : Mask n) (v : Site n) : motion v Sᶜ = (motion v S)ᶜ := by
  simp only [motion,hit_compl,swap_compl]
  split <;> rfl

theorem start (a z : ℝ) (S : Mask n) :
    readout S (fun _ => 1) = 2^(n+2) * (evolve a z n 0 S - evolve a z n 0 Sᶜ) := by
  have hf : (Finset.univ : Mask n) ≠ ∅ := Finset.univ_nonempty.ne_empty
  by_cases he : S = ∅
  · subst S
    simp [readout,phase_empty,states,evolve,hf]
  by_cases hu : S = Finset.univ
  · subst S
    have h (u : Config n) : phase Finset.univ u = -1 := u.2
    simp [readout,h,states,evolve,hf]
  have hc : Sᶜ ≠ ∅ := by simpa
  obtain ⟨a',ha⟩ := Finset.ne_empty_iff_nonempty.mp he
  obtain ⟨b,hb⟩ := Finset.ne_empty_iff_nonempty.mp hc
  have hx : b ∉ S := Finset.mem_compl.mp hb
  have heq : (∑ u, phase S (pair a' b u)) = ∑ u, phase S u :=
    Equiv.sum_comp (Function.Involutive.toPerm (pair a' b) (pair_twice a' b)) _
  have hf' (u) : phase S (pair a' b u) = -phase S u := by
    simp [phase,pair,char_flip,ha,hx]
  simp only [hf',Finset.sum_neg_distrib] at heq
  simp only [readout,mul_one,evolve,ite_eq_right he,ite_eq_right hc,sub_zero,mul_zero]
  linarith

theorem difference (hs : 0 ≤ s) (k : ℕ) (S : Mask n) :
    readout S (fromAll s n k) = 2^(n+2) * scale s ^ k *
      (evolve (slow s) (field s) n k S - evolve (slow s) (field s) n k Sᶜ) := by
  induction k generalizing S with
  | zero => rw [fromAll,pow_zero,one_mulVec,pow_zero,mul_one,start (slow s) (field s)]
  | succ k ih =>
    have he : fromAll s n (k+1) = kernel s n *ᵥ fromAll s n k := by
      simp only [fromAll,pow_succ',mulVec_mulVec]
    rw [he,read_walk hs,evolve,evolve,stepMask,stepMask,
      ← Finset.sum_sub_distrib,Finset.mul_sum,pow_succ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ih,ih,weight_compl,motion_compl,swap_compl]
    ring

theorem signed_paths (hs : 0 ≤ s) (n k : ℕ) :
    paths s n k = 2^(n+2)*scale s^k*
      (evolve (slow s) (field s) n k ∅ - evolve (slow s) (field s) n k Finset.univ) := by
  simpa only [readout,phase_empty,one_mul,sum_fromAll,Finset.compl_empty] using
    difference hs k (∅ : Mask n)

theorem short_paths (hs : 0 ≤ s) (hk : k < n+3) :
    paths s n k = 2^(n+2)*scale s^k*evolve (slow s) (field s) n k ∅ := by
  rw [signed_paths hs,sparse _ _ (Finset.univ : Mask n)
    (by simpa only [Finset.card_univ,Fintype.card_fin] using hk),sub_zero]

end
end Theory.KitaevPauli.Ring.LightWalk
