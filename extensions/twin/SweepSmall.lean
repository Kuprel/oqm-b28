import SweepHard
import Kitaev.Cut.Comp

/-! Lift the estimates from the compressed word space. -/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {d h K kc a b : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ}
structure EndSmall (F : Fam d (h+1)) (K kc a b : ℕ) (e E d0 c : ℝ) (dr : ℕ → ℝ) (c' : ℝ) where
  z : ℕ
  hz : z < d
  S : ℕ → Mat
  Λ : ℕ → Mat
  P : ℕ → ℕ → Mat
  R : ℕ → ℕ → Mat
  CL : ℕ → Mat
  CR : ℕ → Mat
  X : ℕ → Mat
  hK : 0 < K
  b0 : ∀ w < 2^(h+1), F.V 0 z w = if w = 0 then 1 else 0
  hR : ∀ t < 2, ∀ o < d, F.R z t o = if t = 0 ∧ o = z then 1 else 0
  sΛ : ∀ q, EndBound h (Λ q)
  flatB : Psd (h+2) fun x y => bond (1+e) h x y + d0 * one x y + lft (S 0) x y - rgt (h+1) (S 0) x y - F.PL (P 0 0) 0 x y - F.QR (R 0 0) 0 x y
  flatL : ∀ k < K, Pos (4*d) (F.lvl K k 1 0 0 (P 0 k) (P 0 k) (R 0 k) (P 0 (k+1)) (R 0 (k+1)) z)
  segB : ∀ s < 2, ∀ σ < 2, Psd (h+2) fun x y =>
    (1 - ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) + 1/((a:ℝ)+b)) * bond (1+e) h x y +
    1/((a:ℝ)+b) * (Λ (s+σ) x y) +
    ((if σ = 0 then d0 else dr s) - (1+E)/((a:ℝ)+b)) * one x y + lft (S (s+σ)) x y - rgt (h+1) (S (s+σ)) x y +
    1/(if s = 0 then (a:ℝ) else b) * (rgt (h+1) (S (s+1)) x y - rgt (h+1) (S s) x y) - F.PL (P (s+σ) 0) 0 x y - F.QR (R (s+σ) 0) 0 x y
  segL : ∀ s < 2, ∀ σ < 2, ∀ k < K, Pos (4*d) (F.lvl K k (1 + (if σ = 0 then 1 else -1)/(if s = 0 then (a:ℝ) else b))
    (-((if σ = 0 then 1 else -1)/(if s = 0 then (a:ℝ) else b))) (if k+1 = kc then E/((a:ℝ)+b) else 0)
    (P (s+σ) k) (P (s+1-σ) k) (R (s+σ) k) (P (s+σ) (k+1)) (R (s+σ) (k+1)) z)
  left : Psd (h+1) fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) +
    ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + S 0 x y - F.CF (CL 0) 0 x y
  levL : ∀ k < K, Pos (2*d) (F.lvL K k (CL k) (R 0 k) (CL (k+1)))
  right : Psd (h+1) fun x y => c * one x y - S 2 x y - F.CF (CR 0) 0 x y
  levR : ∀ k < K, Pos (2*d) (F.lvR K k (CR k) (P 2 k) (CR (k+1)))
  hard : Psd (h+1) fun x y => c' * one x y + last (1+e) h x y - S 0 x y - F.CF (X 0) 0 x y
  levX : ∀ k < K, Pos (2*d) (F.lvR K k (X k) (P 0 k) (X (k+1)))
  short : ∀ k < K, Pos d fun i j => CL k i j + X k i j

namespace EndSmall
variable {F : Fam d (h+1)} {c' : ℝ} (C : EndSmall F K kc a b e E d0 c dr c')

def ramp : EndRamp h K kc a b e E d0 c dr where
  S := C.S
  Λ := C.Λ
  P q k := cut0 K k (F.PL (C.P q k) k)
  R q k := cut0 K k (F.QR (C.R q k) k)
  CL k := cut0 K k (F.CF (C.CL k) k)
  CR k := cut0 K k (F.CF (C.CR k) k)
  sΛ := C.sΛ
  P0 _ := cut0_K _ _
  R0 _ := cut0_K _ _
  L0 := cut0_K _ _
  C0 := cut0_K _ _
  flatB := by rw [cut0_lt C.hK, cut0_lt C.hK]; exact C.flatB
  flatL k hk := by
    rw [cut0_lt hk, cut0_lt hk]
    refine Psd_congr' (F.lvl_psd C.hz (F.zero_vec C.hz C.b0 C.hR k) (C.flatL k hk)) fun x y => ?_
    ring
  segB s hs σ hσ := by rw [cut0_lt C.hK, cut0_lt C.hK]; exact C.segB s hs σ hσ
  segL s hs σ hσ k hk := by
    rw [cut0_lt hk, cut0_lt hk, cut0_lt hk, cut0_lt hk]
    refine Psd_congr' (F.lvl_psd C.hz (F.zero_vec C.hz C.b0 C.hR k) (C.segL s hs σ hσ k hk)) fun x y => ?_
    interval_cases σ
    · simp only [add_zero, ite_true, Nat.sub_zero, ite_mul, zero_mul]; ring
    · simp only [one_ne_zero, ite_false, Nat.add_sub_cancel, ite_mul, zero_mul]; ring
  left := by rw [cut0_lt C.hK]; exact C.left
  levL k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvL_psd (C.levL k hk)
  right := by rw [cut0_lt C.hK]; exact C.right
  levR k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvR_psd (C.levR k hk)

def hardC : EndHard C.ramp c' where
  X k := cut0 K k (F.CF (C.X k) k)
  X0 := cut0_K _ _
  right := by rw [cut0_lt C.hK]; exact C.hard
  lev k hk := by
    show Psd (h+1+k+1) fun x y => lft (cut0 K k (F.CF (C.X k) k)) x y + cut0 K k (F.PL (C.P 0 k) k) x y - _
    rw [cut0_lt hk, cut0_lt hk]; exact F.lvR_psd (C.levX k hk)
  short k hk := by
    show Psd (h+1+k) fun x y => cut0 K k (F.CF (C.CL k) k) x y + cut0 K k (F.CF (C.X k) k) x y
    rw [cut0_lt hk, cut0_lt hk]; exact F.CF_psd (C.short k hk)
end EndSmall

end
end Theory.KitaevCut.Window
