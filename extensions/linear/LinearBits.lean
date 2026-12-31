import ReachReturn
import LogRatioGood

/-!
# Comparing a translated vector with one adjacent flip
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearPass
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Reach
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u : Vec n}

theorem bit_add (x y : Vec n) (i : ℕ) : bit i (x+y) = bit i x + bit i y :=
  (move_sum T i x y).1

theorem bit_smul (x : Vec n) (i : ℕ) (r : ℝ) : bit i (r • x) = r • bit i x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rw [bit0,bit0,mulVec_smul]
    | succ i =>
      apply sides_eq
      · rw [(bit_succ ..).1,sc_top,sc_top,(bit_succ ..).1,ih]
      · rw [(bit_succ ..).2,sc_bot,sc_bot,(bit_succ ..).2,ih]

theorem bit_pos (i : ℕ) (hx : 0 ≤ x) : 0 ≤ bit i x := move_pos T T_pos i hx

theorem bit_mono (i : ℕ) (h : x ≤ y) : bit i x ≤ bit i y := by
  have hp := bit_pos i (sub_nonneg.mpr h)
  rw [show bit i (y-x) = _ from (move_sum T i y x).2] at hp
  exact sub_nonneg.mp hp

theorem bit_T (i : ℕ) (x : Vec n) : T n *ᵥ bit i x = bit i (T n *ᵥ x) := by
  cases n with
  | zero => rw [T,one_mulVec,one_mulVec]
  | succ n =>
    cases i with
    | zero => rw [bit0,bit0]
    | succ i =>
      apply sides_eq
      · rw [(halves_T _).1,(bit_succ ..).2,(bit_succ ..).1,(halves_T _).1]
      · rw [(halves_T _).2,(bit_succ ..).1,(bit_succ ..).2,(halves_T _).2]

theorem bit_J (i : ℕ) (x : Vec n) : J n *ᵥ bit i x = bit i (J n *ᵥ x) := by
  cases n with
  | zero => rw [J,one_mulVec,one_mulVec]
  | succ n =>
    cases i with
    | zero =>
      rw [bit0,bit0]
      apply sides_eq
      · rw [(halves_J _).1,(halves_T _).1,(halves_T _).2,(halves_J _).2]
      · rw [(halves_J _).2,(halves_T _).2,(halves_T _).1,(halves_J _).1]
    | succ i =>
      apply sides_eq
      · rw [(halves_J _).1,(bit_succ ..).2,(bit_succ ..).1,(halves_J _).1,bit_T]
      · rw [(halves_J _).2,(bit_succ ..).1,(bit_succ ..).2,(halves_J _).2,bit_T]

theorem pair_apply (x : Vec n) (i : ℕ) (a : Cube n) :
    pair i x a = x (LogRatio.edge n i a) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rw [pair0,LogRatio.act_J,LogRatio.edge_zero]
    | succ i =>
      cases a with
      | inl a => exact ih (kept x) i a
      | inr a => exact ih (added x) i a

theorem extra_pair (x : Vec n) (hi : n ≤ i) : pair i x = x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      apply sides_eq
      · rw [(pair_succ ..).1,ih _ (by omega : n ≤ i)]
      · rw [(pair_succ ..).2,ih _ (by omega : n ≤ i)]

def Bounded (u : Vec n) (K : ℝ) := 1 ≤ K ∧ ∀ i, pair i u ≤ K • u

theorem bound (hc : 0 < c) (hct : c ≤ t) (ht : t ≤ 1) (hu : Good (D t n) u s) :
    Bounded u (Real.exp (35*(1-Real.log c/3))) := by
  have hlog := Real.log_nonpos hc.le (hct.trans ht)
  have hb : 1 ≤ Real.exp (35*(1-Real.log c/3)) :=
    Real.one_le_exp_iff.mpr (by linarith)
  refine ⟨hb, fun i => ?_⟩
  by_cases hi : i < n
  · intro a
    rw [pair_apply]
    exact LogRatio.one_flip_uniform hc hct ht hu hi _
  · rw [extra_pair _ (not_lt.mp hi)]
    exact fun a => le_mul_of_one_le_left (hu.nonneg a) hb

end
end Theory.KitaevCut.LinearPass
