import ExcursionBlocks

/-!
# An ordinary walk and a walk with one marked step

A marked step moves from the ordinary to the reversed block. All powers
and both recurrences start at a single vacuum state.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Excursions
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

noncomputable def plain (t : ℝ) (n : ℕ) : ℕ → Cube (n+1) → ℝ
  | 0 => Walk.blank (n+1)
  | i+1 => upper t n *ᵥ plain t n i

noncomputable def marked (t : ℝ) (n : ℕ) : ℕ → Cube (n+1) → ℝ
  | 0 => 0
  | i+1 => lower t n *ᵥ marked t n i + (2:ℝ) • (T (n+1) *ᵥ plain t n i)

def factor (t : ℝ) (n i : ℕ) := (peak t n ^ i)⁻¹

def scaled (t : ℝ) (n i : ℕ) := factor t n i • plain t n i

def crossing (t : ℝ) (n i : ℕ) := factor t n i • marked t n i

def seed (t : ℝ) (n : ℕ) := u t n (vac (n+1))

theorem seed_pos (ht : 0 < t) (n : ℕ) : 0 < seed t n :=
  (ground ht n).pos (endpoint ht n).neg (endpoint ht n).conn _

theorem scale_step (ht : 0 < t) (n i : ℕ) :
    peak t n * factor t n (i+1) = factor t n i := by
  rw [factor,factor,pow_succ',mul_inv,← mul_assoc,mul_inv_cancel₀ (peak_pos ht n).ne',
    one_mul]

theorem scaled_step (ht : 0 < t) (n i : ℕ) :
    upper t n *ᵥ scaled t n i = peak t n • scaled t n (i+1) := by
  rw [scaled,scaled,mulVec_smul,plain.eq_2,smul_smul,scale_step ht]

theorem crossing_step (ht : 0 < t) (n i : ℕ) :
    lower t n *ᵥ crossing t n i + (2:ℝ) • (T (n+1) *ᵥ scaled t n i) =
      peak t n • crossing t n (i+1) := by
  rw [crossing,crossing,scaled,mulVec_smul,mulVec_smul,marked.eq_2,smul_smul (peak t n),
    scale_step ht,smul_add,smul_comm (2:ℝ)]

theorem scaled_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (scaled t n) atTop (𝓝 (seed t n • u t n)) := by
  have h₀ : scaled t n 0 = Walk.blank (n+1) := by simp [scaled,factor,plain]
  have hs : seed t n = u t n ⬝ᵥ scaled t n 0 := by simp [seed,h₀,Walk.blank]
  rw [hs]
  have hg := ground ht n
  have he := endpoint ht n
  apply power_limit (upper_tr ht n) (upper_pos ht) (peak_pos ht n) (upper_bound ht)
    ((upper_eigen _ _).mpr hg.sq) (scaled_step ht n)
  · simp [h₀,Walk.blank]
  intro v hv hr
  exact anchored he.neg he.conn (hg.pos he.neg he.conn) hg.sq
    ((upper_eigen _ _).mp hv) hg.unit hr

theorem crossing_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (crossing t n) atTop (𝓝 (seed t n • Susceptibility.response t n)) := by
  have hx := (tendsto_const_nhds (x := (2:ℝ))).smul
    (mulVec_limit (tendsto_const_nhds (x := T (n+1))) (scaled_limit ht n))
  refine driven_limit (lower_tr ht n) (lower_pos ht) (peak_gap ht n)
    (sub_lt_self _ (by positivity)) (lower_bound ht) (crossing_step ht n) ?_ hx
  rw [mulVec_smul,mulVec_smul,smul_comm (2:ℝ),← smul_add,← source,lower_solution ht,
    smul_comm]

end
end Theory.KitaevCut.Excursions
