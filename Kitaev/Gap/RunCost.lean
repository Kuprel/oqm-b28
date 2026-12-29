import Kitaev.Gap.RingMain

/-!
# Joint control of flip coefficients and run counts

When the bit immediately before a flip is zero, only the starts inside
the flipped block can change the count. Otherwise the flip coefficient
contains the small factor `1 - 2*α`. Keep this dependence in the double
commutator bounds.
-/

set_option autoImplicit false
namespace Theory.KitaevGap.Ring
open Matrix Theory.ManyBitPauli UnsolvedTargets.Kitaev KitaevBound KitaevPauli KitaevPauli.Ring
open scoped Fin.CommRing
noncomputable section
variable {N : ℕ} [NeZero N]

/-- A changed run must see a changed site. -/
private theorem hit {x y : Bits N} {i : Fin N} (h : run 16 i y ≠ run 16 i x) :
    ∃ p : ℕ, p < 16 ∧ y (i + (p : Fin N)) ≠ x (i + (p : Fin N)) := by
  by_contra! hh
  apply h
  unfold run
  exact if_congr (forall₂_congr fun p hp => by rw [hh p hp]) rfl rfl

private theorem run_diff (i : Fin N) (x y : Bits N) : |run 16 i y - run 16 i x| ≤ 1 := by
  rcases run_or 16 i y with a | a <;> rcases run_or 16 i x with b | b <;> rw [a,b] <;> norm_num

/-- A zero at `j` blocks every affected run starting before the two sites. -/
theorem cnt_blocked {x y : Bits N} {j : Fin N} (hx : x j = 0) (hy : y j = 0)
    (hs : ∀ i, y i ≠ x i → i = j + 1 ∨ i = j + 1 + 1) : |cnt 16 y - cnt 16 x| ≤ 2 := by
  rw [cnt, cnt, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have bound (i : Fin N) : |run 16 i y - run 16 i x| ≤
      (if i = j + 1 then 1 else 0) + (if i = j + 1 + 1 then 1 else 0) := by
    split_ifs with a b
    · linarith [run_diff i x y]
    · simpa using run_diff i x y
    · simpa using run_diff i x y
    by_cases he : run 16 i y = run 16 i x
    · simp [he]
    obtain ⟨p,hp,hd⟩ := hit he
    have h : ∃ q : ℕ, q < 16 ∧ i + (q : Fin N) = j := by
      rcases hs _ hd with eq | eq
      · cases p with
        | zero => simp [a] at eq
        | succ q => exact ⟨q, by omega, by simpa only [Nat.cast_succ, ← add_assoc, add_left_inj] using eq⟩
      · rcases p with _ | _ | p
        · simp at eq; contradiction
        · simp [a] at eq
        · exact ⟨p, by omega, by simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc,
            add_left_inj] using eq⟩
    obtain ⟨q,hq,eq⟩ := h
    have stop (v : Bits N) (hv : v j = 0) : run 16 i v = 0 := by
      rw [run, ite_eq_right]
      exact fun ok => by simpa [eq, hv] using ok q hq
    simp [stop x hx, stop y hy]
  exact (Finset.sum_le_sum fun i _ => bound i).trans (by simp [Finset.sum_add_distrib]; norm_num)

/-- The union of the two sets of affected starts has at most 17 elements. -/
theorem cnt_pair (hN : 17 ≤ N) (i : Fin N) (x : Bits N) :
    |cnt 16 (pairFlip i x) - cnt 16 x| ≤ 17 := by
  rw [cnt, cnt, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let f (j : Fin N) := |run 16 j (pairFlip i x) - run 16 j x|
  let g (p : ℕ) := f (i + 1 - (p : Fin N))
  have e : ∑ j, f j = ∑ p ∈ Finset.range N, g p := by
    unfold g
    rw [← Fin.sum_univ_eq_sum_range (fun p => f (i + 1 - (p : Fin N)))]
    exact (Fintype.sum_equiv (Equiv.subLeft (i+1)) _ _ fun j => by
      rw [Equiv.subLeft_apply, Fin.cast_val_eq_self]).symm
  have z : ∑ p ∈ Finset.range (N-17), g (17+p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp := Finset.mem_range.mp hp
    let j := i + 1 - ((17+p : ℕ) : Fin N)
    have eq : j + ((17+p : ℕ) : Fin N) = i + 1 := sub_add_cancel _ _
    change |run 16 j (pairFlip i x) - run 16 j x| = 0
    rw [pair_run j i, sub_self, abs_zero]
    intro q hq
    constructor
    · intro h
      apply site_ne j (by omega : q+1 < N) (by omega : 17+p < N) (by omega)
      rw [eq, Nat.cast_add, Nat.cast_one, ← add_assoc, h]
    · exact fun h => site_ne j (by omega : q < N) (by omega : 17+p < N) (by omega)
        (h.trans eq.symm)
  change ∑ j, f j ≤ 17
  have s := Finset.sum_range_add g 17 (N-17)
  rw [Nat.add_sub_cancel' hN, z, add_zero] at s
  rw [e, s]
  calc
    _ ≤ ∑ _p ∈ Finset.range 17, (1 : ℝ) := Finset.sum_le_sum fun _ _ => run_diff _ _ _
    _ = 17 := by simp

variable {α L : ℝ}

theorem weighted_single (hN : 17 ≤ N) (ha : α ∈ Set.Icc (500/1031 : ℝ) (1/2))
    (x : Bits N) (j : Fin N) :
    ‖((1-(α:ℂ)) + (α:ℂ) * ↑(z (x j))) * ∏ i ∈ Finset.Iio (j+1), (z (x i) : ℂ)‖ *
      (cnt 16 (Ring.flip (j+1) x) - cnt 16 x)^2 ≤ 8 := by
  rw [norm_mul, norm_prod, Finset.prod_congr rfl fun i _ => norm_z (x i),
    Finset.prod_const_one, mul_one, show (1-(α:ℂ)) + (α:ℂ) * ↑(z (x j)) =
      ((1-α+α*z (x j) : ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  have hj : j ≠ j + 1 := by
    simpa using site_ne j (by omega : 0 < N) (by omega : 1 < N) (by decide)
  by_cases hx : x j = 0
  · have h : |cnt 16 (Ring.flip (j+1) x) - cnt 16 x| ≤ 2 := by
      refine cnt_blocked hx (by rw [flip_other hj, hx]) fun i hi => Or.inl ?_
      exact of_not_not fun he => hi (flip_other he x)
    have s := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    simp [z, hx]
    linarith
  · have h := cnt_flip (by omega : 16 ≤ N) (j+1) x
    norm_num at h
    have s := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    rw [z, ite_eq_right hx, abs_of_nonneg (by linarith [ha.2])]
    nlinarith only [s, ha.1, ha.2]

private theorem weighted_pair (hN : 17 ≤ N) (ha : α ∈ Set.Icc (500/1031 : ℝ) (1/2))
    (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (h : 2 < N) (x : Bits N) (j : Fin N) :
    ‖(-(((ringRule hα h 0).weight x j * gauge x * gauge (pairFlip (j+1) x) : ℝ):ℂ))‖ *
      (cnt 16 (pairFlip (j+1) x) - cnt 16 x)^2 ≤ 17/4 := by
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, gauge_one,
    gauge_one, mul_one, mul_one]
  change |α*(1-α+α*z (x j))| * _ ≤ _
  have hj : j ≠ j + 1 := by
    simpa using site_ne j (by omega : 0 < N) (by omega : 1 < N) (by decide)
  have hj' : j ≠ j + 1 + 1 := by
    simpa only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, add_zero, ← add_assoc] using
      site_ne j (by omega : 0 < N) (by omega : 1+1 < N) (by decide)
  by_cases hx : x j = 0
  · have b : |cnt 16 (pairFlip (j+1) x) - cnt 16 x| ≤ 2 := by
      refine cnt_blocked hx (by rw [pairFlip, flip_other hj', flip_other hj, hx]) fun i hi => ?_
      by_contra! he
      exact hi (by rw [pairFlip, flip_other he.2, flip_other he.1])
    have s := sq_le_sq' (abs_le.mp b).1 (abs_le.mp b).2
    simp [z, hx, abs_of_pos hα.1]
    nlinarith [ha.2, hα.1]
  · have b := cnt_pair hN (j+1) x
    have s := sq_le_sq' (abs_le.mp b).1 (abs_le.mp b).2
    rw [z, ite_eq_right hx, abs_of_nonneg (mul_nonneg hα.1.le (by linarith [ha.2]))]
    have k : α*(1-α+α*(-1)) ≤ 15500/1031^2 := by
      nlinarith [ha.1]
    exact (mul_le_mul k s (sq_nonneg _) (by norm_num)).trans (by norm_num)

/-- At low energy the commutator estimate for sixteen-site runs uses
23/5 in place of the general coefficient 3·16². -/
theorem runTransfer16 (hN : 17 ≤ N) (ha : α ∈ Set.Icc (500/1031 : ℝ) (1/2))
    (hL : L ≤ 8/10^4) : RunTransfer N α L 16 (23/5) := by
  intro v hv hs t ht
  have h2 : 2 < N := by omega
  have hα : α ∈ Set.Ioc (0:ℝ) (1/2) := ⟨lt_of_lt_of_le (by norm_num) ha.1, ha.2⟩
  refine transfer_of_dd h2 hv ht fun he => ?_
  have q := dd_weighted (n := cnt 16) (M := charge N α) (w := charge N α *ᵥ v)
    (u := v) (a := 25) (B := 8) (by norm_num) (by norm_num)
    (fun x _ u => charge_row α x u) (fun k => flip_invol (k+1)) (weighted_single hN ha)
  have b := dd_weighted (n := cnt 16) (M := hamiltonian N α) (w := v) (u := v)
    (a := 1) (B := 17/4) (by norm_num) (by norm_num)
    (fun x hx u => ham_row hα h2 (by by_contra c; exact hx (hs x c)) u)
    (fun k => pair_invol (k+1)) (weighted_pair hN ha hα h2)
  rw [Fintype.card_fin, he] at q
  rw [Fintype.card_fin] at b
  have m := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg' v)
  linarith only [(abs_le.mp q).2, (abs_le.mp b).1, m, mul_le_mul_of_nonneg_right hL m]

end
end Theory.KitaevGap.Ring
