import CutRaiseAction

/-!
# Integer bounds for one component, with no matrix multiplication
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Raising
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n k c : ℕ} {u v : Cube n → ℝ} {s t a b : ℝ}
variable {w y z : Cube n → ℤ} {p h m : ℤ}

/-- On an occupied bit the negative sign swaps the two endpoints. -/
noncomputable def high : ∀ n, (Cube n → ℤ) → (Cube n → ℤ) → Cube n → ℤ
  | 0, _, r => r
  | n+1, l, r => Sum.elim
      (high n (l ∘ Sum.inl) (r ∘ Sum.inl))
      (fun i => 2*r (Sum.inl i) - high n (r ∘ Sum.inr) (l ∘ Sum.inr) i)

theorem bounds {l r : Cube n → ℤ}
    (h : ∀ i, (l i : ℝ) ≤ u i ∧ u i ≤ (r i : ℝ)) (i : Cube n) :
    (high n r l i : ℝ) ≤ (op n *ᵥ u) i ∧ (op n *ᵥ u) i ≤ (high n l r i : ℝ) := by
  induction n with
  | zero =>
    rw [op,one_mulVec]
    exact h i
  | succ n ih =>
    cases i with
    | inl i =>
      rw [left]
      exact ih (u := u ∘ Sum.inl) (l := l ∘ Sum.inl) (r := r ∘ Sum.inl)
        (fun j => h (Sum.inl j)) i
    | inr i =>
      rw [right]
      have v := ih (u := u ∘ Sum.inr) (l := l ∘ Sum.inr) (r := r ∘ Sum.inr)
        (fun j => h (Sum.inr j)) i
      simp only [high,Sum.elim_inr,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
      constructor <;> linarith [h (Sum.inl i)]

noncomputable def test (w z : Cube n → ℤ) (i : Cube n) : ℤ :=
  10000 * high n (w-z) (w+z) i + 569 * (w+z) i

theorem negative {i : Cube n} (he : ∀ j, |(u - PackedCut.vec w) j| ≤ PackedCut.vec z j) (hs : test w z i < 0) :
    10000 * (op n *ᵥ u) i + 569 * u i < 0 := by
  have hb (j : Cube n) : ((w-z) j : ℝ) ≤ u j ∧ u j ≤ ((w+z) j : ℝ) := by
    have v := abs_le.mp (he j)
    simp only [Pi.sub_apply,Pi.add_apply,PackedCut.vec,Int.cast_sub,Int.cast_add] at v ⊢
    constructor <;> linarith
  have hl : 10000 * (high n (w-z) (w+z) i : ℝ) + 569 * ((w+z) i : ℝ) < 0 := by
    unfold test at hs
    exact_mod_cast hs
  linarith only [(bounds hb i).2,(hb i).2,hl]

theorem root_negative {i : Cube n} (hc : Cert p h m w y z)
    (hs : test w z i < 0) (ht : 0 < t) (hr : (D t n).det = 0)
    (hu : Good (D t n) u 0) :
    10000 * (op n *ᵥ u) i + 569 * u i < 0 := by
  obtain ⟨r,hp,he⟩ := hc.check.uniform.test.band ht hr hu
  have hv := negative he hs
  rw [mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hv
  apply neg_of_mul_neg_right _ hp.le
  linarith only [hv]

end
end Theory.KitaevCut.Raising
