import CutDirection

/-!
# A pointwise certificate which confines every positive root

The reflection can move part of the signed derivative into positive
coordinates without changing its pairing with the positive kernel vector.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Localization
open Matrix Join Filter Set KitaevLimit
open scoped Topology
noncomputable section

variable {n : ℕ} {t c d : ℝ}

structure Sweep (H : Mat n) : Prop where
  dual : ∀ s : ℝ, 0 < s → Dual s H
  row : ∀ i, 0 < H (vac n) i

theorem positive {u : Cube n → ℝ} (ht : 0 < t) (hu : Good (D t n) u 0) :
    ∀ i, 0 < u i := hu.pos (site ht n).neg (site ht n).conn

theorem Sweep.fixed {H : Mat n} (s : Sweep H) {u : Cube n → ℝ}
    (ht : 0 < t) (hu : Good (D t n) u 0) : H *ᵥ u = u := by
  obtain ⟨k,hk,h⟩ := (s.dual t ht).ground ht hu
  have hpos : 0 < (H *ᵥ u) (vac n) := by
    change 0 < ∑ i, H (vac n) i * u i
    exact Finset.sum_pos (fun i _ => mul_pos (s.row i) (positive ht hu i)) Finset.univ_nonempty
  rw [hk,Pi.smul_apply,smul_eq_mul] at hpos
  have pos := pos_of_mul_pos_left hpos (hu.nonneg _)
  have eq : k = 1 := by nlinarith
  rw [hk,eq,one_smul]

def slack (H : Mat n) (w a : Cube n → ℝ) : Cube n → ℝ :=
  (2:ℝ) • (direction n *ᵥ w) + a - Hᵀ *ᵥ a

theorem slack_dot {H : Mat n} (s : Sweep H) {u : Cube n → ℝ}
    (ht : 0 < t) (hu : Good (D t n) u 0) (w a : Cube n → ℝ) :
    u ⬝ᵥ slack H w a = 2 * (u ⬝ᵥ (direction n *ᵥ w)) := by
  rw [slack,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_mulVec u Hᵀ,← mulVec_transpose,transpose_transpose,s.fixed ht hu,
    add_sub_cancel_right]

structure Enclosure (c d : ℝ) (H : Mat n) (w a : Cube n → ℝ) : Prop where
  sweep : Sweep H
  pos : ∀ i, 0 < slack H w a i
  error : ∀ i, 2 * |(D c n *ᵥ w) i| ≤ d * slack H w a i

theorem Enclosure.covers {H : Mat n} {w a : Cube n → ℝ}
    (h : Enclosure c d H w a) (ht : 0 < t) (hr : (D t n).det = 0) :
    |t-c| ≤ d := by
  obtain ⟨u,hu⟩ := root_witness ht hr
  have he := pairing ht hu c w
  have ep := slack_dot h.sweep ht hu w a
  have ez : 0 < u ⬝ᵥ slack H w a :=
    Finset.sum_pos (fun i _ => mul_pos (positive ht hu i) (h.pos i)) Finset.univ_nonempty
  have hp : 0 < u ⬝ᵥ (direction n *ᵥ w) := by linarith
  have h₁ : 2 * |u ⬝ᵥ (D c n *ᵥ w)| ≤ d * (u ⬝ᵥ slack H w a) := by
    unfold dotProduct
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (hu.nonneg i)]
    have j := mul_le_mul_of_nonneg_left (h.error i) (hu.nonneg i)
    linarith
  have h₂ : u ⬝ᵥ (D c n *ᵥ w) = -((t-c) * (u ⬝ᵥ (direction n *ᵥ w))) := by linarith
  rw [h₂,abs_neg,abs_mul,abs_of_pos hp,ep] at h₁
  exact le_of_mul_le_mul_right (by linarith : |t-c| * (u ⬝ᵥ (direction n *ᵥ w)) ≤
    d * (u ⬝ᵥ (direction n *ᵥ w))) hp

theorem Enclosure.width {H : Mat n} {w a : Cube n → ℝ}
    (h : Enclosure c d H w a) : lastRoot n - firstRoot n ≤ 2*d := by
  have f := (abs_le.mp (h.covers (firstRoot_least n).1.1 (firstRoot_least n).1.2)).1
  have l := (abs_le.mp (h.covers (lastRoot_greatest n).1.1 (lastRoot_greatest n).1.2)).2
  linarith

/-- It suffices that the enclosures narrow along some unbounded set of sizes. -/
theorem single_of_enclosures {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ c d : ℝ, d ≤ δ ∧
      ∃ H : Mat n, ∃ w a, Enclosure c d H w a) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  rw [single_iff_limits hp]
  by_contra hn
  have lt := rootLimit_le_lastLimit.lt_of_ne hn
  have lim := lastRoot_tendsto.sub firstRoot_tendsto
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (lim.eventually (lt_mem_nhds (show (lastLimit-rootLimit)/2 < lastLimit-rootLimit by linarith)))
  obtain ⟨k,hk,_,_,hd,_,_,_,e⟩ := hc ((lastLimit-rootLimit)/5) (by linarith) N
  have h : (lastLimit-rootLimit)/2 < lastRoot k - firstRoot k := hN k hk
  linarith [e.width]

end
end Theory.KitaevCut.Localization
