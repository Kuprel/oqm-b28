import InsetLocalSegment

/-!
# A length independent bound for the change in the even pairing
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Theory.KitaevCut.Inset.Neighborhood
open Ends Galerkin Transfer Filter Topology Finset Matrix
noncomputable section

variable {r e t : ℝ} {p q a b u : Series} {n : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] {A : Basis I} {B : Basis J}
  {T C : Joint I J}

theorem controlled_sum {κ : Type} [Fintype κ] (w : κ → ℝ) (f : κ → Series → ℝ)
    (hf : ∀ i, Controlled r (f i)) :
    Controlled r (fun u => ∑ i, w i * f i u) := by
  choose K hK h using hf
  refine ⟨∑ i, |w i| * K i, sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hK i)), ?_⟩
  intro n u hu
  dsimp only
  rw [Finset.sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun i _ => ?_)
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hu) (abs_nonneg _)

variable [DecidableEq I] [DecidableEq J]

theorem uniform_charge (hr : 1 < r) (ha : A.Valid) (hl : A.Stable) (hb : B.Stable)
    (ht : Tᵀ = T) (ho : opposite A.tag T) (C : Joint I J) :
    let Φ := (multiplier r (A.col true) (B.col false) T C).act
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {j : ℕ} {u : Series}, Short j u → Step u →
      |pair r (Φ u) (plus 1 u) - pair r (Φ u) (plus 0 u)| ≤ M * amp r u ^ 2 := by
  let f (k : PairIndex I J) (u : Series) :=
    outerCharge 1 1 A B u k - outerCharge 0 1 A B u k
  have h (k : PairIndex I J) : Controlled r (f k) :=
    charge_control hr k.1 (hl.margin true _) (hb.margin false _)
      (hl.margin true _) (hb.margin false _)
  obtain ⟨M,hM,hf⟩ := controlled_sum (amount T C) f h
  refine ⟨M,hM,fun {j u} hu hs => ?_⟩
  have hp : Ends.Pure 1 u := by simp [Ends.Pure,hs.even]
  have hz : Stops (depth j) u := hu
  have q := multiplier_charge hz hs.empty hp (show r ≠ 0 by linarith) ha hl hb ht ho
  rw [q 1 C, q 0 C, collectPairs,collectPairs, ← sum_sub_distrib]
  simpa only [f,_root_.mul_sub] using hf hz

end
end Theory.KitaevCut.Inset.Neighborhood
