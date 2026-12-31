import TrailOrders

/-!
# Either a subset of flips or its complement has low cost
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

theorem mark_bit (j i : Fin (n+3)) :
    mark j i = (if j=i-1 then 1 else 0) + (if j=i-1-1 then 1 else 0) := by
  simp only [mark,pairFlip,flip,Pi.zero_apply,eq_sub_iff_add_eq]
  simp only [eq_comm (a := i) (b := j+1+1),eq_comm (a := i) (b := j+1)]
  split_ifs <;> simp

theorem route_complement (T : Finset (Fin (n+3))) : route Tᶜ = route T := by
  have h0 : ∑ j : Fin (n+3), mark j = 0 := by
    funext i
    simp [Finset.sum_apply,mark_bit,Finset.sum_add_distrib,show (1:Fin 2)+1=0 by decide]
  have hh := Finset.sum_compl_add_sum T mark
  rw [h0] at hh
  have h1 := congrArg (fun x => x + ∑ j ∈ T, mark j) hh
  simp only [add_assoc,doubled,add_zero,zero_add] at h1
  rw [route,route,h1]

theorem fee_product (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : k+m=n+3) :
    (cost α / 6)^(n+3) ≤ fee α n k * fee α n m := by
  have h0 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n+3 by omega)
  rw [show n+3-k=m by omega] at h0
  have h1 : ((n+3).factorial:ℝ) ≤ 2^(n+3) * k.factorial * m.factorial := by
    exact_mod_cast (h0.ge.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (n+3) k))))
  have h2 : fee α n (n+3) ≤ 2^(n+3) * (fee α n k * fee α n m) := by
    have hp := (cost_mem ha).1
    unfold fee
    apply le_trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    rw [mul_mul_mul_comm (k.factorial:ℝ),← pow_add,h]
    exact le_of_eq (by ring)
  have hh := (fee_lower ha n).trans h2
  rw [show cost α / 6 = (cost α / 3) / 2 by ring,div_pow,div_le_iff₀ (by positivity),mul_comm _ (2^(n+3):ℝ)]
  exact hh

theorem price_squared (ha : α ∈ Ioo (0:ℝ) (1/2)) (u : Config n) :
    (cost α / 6)^(n+3) ≤ amount α n (n+3) u ^ 2 := by
  obtain ⟨T,hT⟩ := routes u
  have hh := Finset.card_add_card_compl T
  rw [Fintype.card_fin] at hh
  have h (S : Finset (Fin (n+3))) (he : u.1 = route S) :
      fee α n S.card ≤ amount α n (n+3) u := by
    have hk := Finset.card_le_univ S
    rw [Fintype.card_fin] at hk
    exact (fee_route ha rfl he).trans (amount_mono ha n hk u)
  rw [sq]
  exact (fee_product ha hh).trans
    (mul_le_mul (h T hT) (h Tᶜ (hT.trans (route_complement T).symm))
      (fee_nn ha _ _) (amount_nn ha _ _ _))

end
end Theory.KitaevPauli.Ring.Trail
