import Kitaev.Cut.Cubic

/-!
Continue from the last certified coupling by excluding exact zero modes
on an unbounded set of lengths. No uniform lower bound is needed there.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set KitaevLimit

theorem continuous_signed (n : ℕ) : Continuous (fun e => D e n) := by
  induction n with
  | zero =>
    change Continuous (fun e : ℝ => (e-1) • (1 : Matrix (Cube 0) (Cube 0) ℝ))
    fun_prop
  | succ n ih =>
    simp only [D, P]
    exact ih.matrix_fromBlocks (by fun_prop) (by fun_prop)
      (ih.neg.sub continuous_const)

theorem continue_sign_between {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (start : ∃ u s, Good (D a n) u s ∧ s < 0)
    (free : ∀ e ∈ uIcc a b, ∀ v, D e n *ᵥ v = 0 → v = 0) :
    ∃ u s, Good (D b n) u s ∧ s < 0 := by
  let f (t : ℝ) := a + t*(b-a)
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t ∈ uIcc a b := by
    unfold f
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]; constructor <;> nlinarith [ht.1,ht.2]
    · rw [uIcc_of_ge h]; constructor <;> nlinarith [ht.1,ht.2]
  have st (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := site ((lt_min ha hb).trans_le (hf t ht).1) n
  have key : ∃ u s, Good (D (f 1) n) u s ∧ s < 0 := by
    refine sign_path (A := fun t => D (f t) n) ((continuous_signed n).comp
      (show Continuous f by unfold f; fun_prop)) ?_ ?_ ?_ ?_
    · intro t ht
      exact exists_good (st t ht).dsym (st t ht).neg (st t ht).conn
    · intro t ht u s v r hu hv
      exact eig_unique (st t ht).dsym (hu.pos (st t ht).neg (st t ht).conn)
        hv.nonneg hv.ne hu.eig hv.eig
    · intro t ht u s hu hzero
      exact hu.ne (free _ (hf t ht) u (by rw [hu.eig, hzero, zero_smul]))
    · simpa [f] using start
  simpa [f] using key

theorem continue_sign {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ)
    (start : ∃ u s, Good (D a n) u s ∧ s < 0)
    (free : ∀ e ∈ Icc a b, ∀ v, D e n *ᵥ v = 0 → v = 0) :
    ∃ u s, Good (D b n) u s ∧ s < 0 := by
  apply continue_sign_between ha (ha.trans_le hab) n start
  rwa [uIcc_of_le hab]

/-- The first premise is exactly the endpoint case of checks/cut/lean/Zero.lean
(square_lower). Only the second premise needs new certificates. -/
theorem density_zero_of_no_roots {α : ℝ} (ha : 1/3 < α) (hb : α ≤ 500/1031)
    (base : ∀ n (v : Cube n → ℝ), 1/1000 * (v ⬝ᵥ v) ≤ q (D (31/500) n) v)
    (free : ∀ n : ℕ, ∃ m ≥ n, ∀ e ∈ Icc (31/500) ((1-2*α)/α),
      ∀ v, D e m *ᵥ v = 0 → v = 0) : densityE α = 0 := by
  have he : 31/500 ≤ (1-2*α)/α := (le_div_iff₀ (by linarith : 0 < α)).mpr (by linarith)
  have hp : 0 < (1-2*α)/α := by linarith
  have st := site hp
  choose u s good using fun n => exists_good (st n).dsym (st n).neg (st n).conn
  apply density_zero_of_cofinal_sign ha (by linarith) (s := s) (fun n => ⟨_, good n⟩)
  intro n
  obtain ⟨m, hm, hf⟩ := free n
  have start := ground_sign (by norm_num : (0:ℝ) < 31/500) (by norm_num)
    (κ := 1/1000) (by norm_num) base m
  obtain ⟨v, r, hv, hr⟩ := continue_sign (by norm_num) he m start hf
  have eq := eig_unique (st m).dsym (hv.pos (st m).neg (st m).conn)
    (good m).nonneg (good m).ne hv.eig (good m).eig
  exact ⟨m, hm, eq ▸ hr.le⟩

end Theory.KitaevCut

