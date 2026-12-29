import ZoneCost

set_option autoImplicit false
namespace Theory.KitaevCut.Zone
open Pack

def zleft (S A D c d e f p s : ℕ) : ℕ :=
  tax c d e f
    (U D S (Nat.add (Nat.add (Nat.mul 2 (Nat.add p s)) 4) A))
    (V D (Nat.mul 2 (Nat.add p s)) (Nat.add S A)) s p
def zright (S A D c d e f p s : ℕ) : ℕ :=
  tax c d e f
    (U D (Nat.mul 2 (Nat.add p s)) (Nat.add S A))
    (V D S (Nat.add (Nat.add (Nat.mul 2 (Nat.add p s)) 4) A)) p s

theorem cell_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (cell 200 x : ℝ) ≤ 200*x ∧ 200*x ≤ cell 200 x + 1 := by
  have a := cell_le (N := 200) h0
  have b := le_cell (N := 200) (by decide) h1
  norm_num at a b
  exact ⟨a,b⟩

theorem left_price {K0 K1 γ fee base x y : ℝ} {A D c d e f : ℕ}
    (k0 : 0 ≤ K0) (k1 : 0 ≤ K1) (hp : 0 < D)
    (p : Paid K0 K1 γ fee base D c d e f)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (S T : ℕ) :
    base + fee * price γ (A/800) (D/800) ((((S:ℝ)-T)/400-x + (T/400-y))/2)
      (K0+K1*cell 200 y) (K0+K1*cell 200 x) ≤
      (zleft S A D c d e f (cell 200 x) (cell 200 y) : ℝ)/131072 := by
  have a := cell_bounds hx.1 hx.2
  have b := cell_bounds hy.1 hy.2
  unfold zleft
  apply tax_le k0 k1 p
  · apply inner_bound hp
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    linarith
  · apply outer_bound hp
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    linarith

theorem right_price {K0 K1 γ fee base x y : ℝ} {A D c d e f : ℕ}
    (k0 : 0 ≤ K0) (k1 : 0 ≤ K1) (hp : 0 < D)
    (p : Paid K0 K1 γ fee base D c d e f)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (S T : ℕ) :
    base + fee * price γ (A/800) (D/800) ((y-((S:ℝ)-T)/400 + (x-T/400))/2)
      (K0+K1*cell 200 x) (K0+K1*cell 200 y) ≤
      (zright S A D c d e f (cell 200 x) (cell 200 y) : ℝ)/131072 := by
  have a := cell_bounds hx.1 hx.2
  have b := cell_bounds hy.1 hy.2
  unfold zright
  apply tax_le k0 k1 p
  · apply inner_bound hp
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    linarith
  · apply outer_bound hp
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    linarith

section
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

theorem enlarge {k k' : X → ℝ} {m : K → X → ℝ} {γ : ℝ}
    (h : F.Noise m k γ) (hk : ∀ x, k x ≤ k' x) : F.Noise m k' γ := by
  intro ψ hψ
  refine (h ψ hψ).trans (add_le_add_left ?_ _)
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hk x) (sq_nonneg _)

theorem mean_bound {x y x' y' A : ℝ} (hd : x=x' ∨ y=y') (hx : |x-x'| ≤ 2*A) (hy : |y-y'| ≤ 2*A) :
    |(x+y)/2 - (x'+y')/2| ≤ A := by
  rw [abs_le] at *
  rcases hd with h | h <;> constructor <;> linarith

end
end Theory.KitaevCut.Zone
