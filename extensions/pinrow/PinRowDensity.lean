import PinRowCompare

/-!
# A finite density bound allowing a loss in the comparison
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p K h z : ℝ}

open KitaevPauli KitaevBlock UnsolvedTargets.Kitaev
open scoped ComplexOrder
variable {α e : ℝ}

theorem cut_trial (hr : 1-α = α*(1+e)) {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) :
    cutE α (n+1) ≤ (α^2/2) * q (A e n) u := by
  have estimate := (cut_bottom n α).1.dotProduct_mulVec_nonneg (cast n u)
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star,
    energy, smul_mulVec, dotProduct_smul, nsq_mulVec (block_herm _ _), smul_eq_mul, smul_eq_mul,
    block_link hr, nsq_smul, nsq_cast, nsq_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, pow_two (sgn _), sgn_sq, one_mul, hu] at estimate
  have r := (Complex.le_def.mp estimate).1
  simp [pow_two] at r
  unfold q
  linarith only [r]

theorem ground_bound {u : Vec n} (ht : 0 < t) (hu : Good (D t n) u s) :
    ((n:ℝ)+1)*bulk t ≤ (1/(2+t))^2/2 * (3*s^2+7) := by
  let a := 1/(2+t)
  have ha : a ∈ Icc (0:ℝ) (1/2) :=
    ⟨by unfold a;positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  have h₀ := (cut_bounds ha (n := n+1) (by omega)).2
  rw [Nat.cast_add,Nat.cast_one] at h₀
  have hr : 1-a = a*(1+t) := by unfold a;field_simp;ring
  have h₁ := cut_trial hr hu.unit
  have h₂ : q (A t n) u ≤ 3 * (s^2+2) := by
    rw [q,A,add_mulVec,add_mulVec]
    have h := dot_add3 (D t n *ᵥ u) (T n *ᵥ u) (L n *ᵥ u)
    rw [unit_image (site ht n).tsym (site ht n).tsq,unit_image (L_symm _) (L_sq _),
      hu.eig,smul_dotProduct,dotProduct_smul,hu.unit,smul_eq_mul,smul_eq_mul] at h
    rw [hu.eig]
    linarith only [h]
  change ((n:ℝ)+1)*densityE a ≤ a^2/2 * (3*s^2+7)
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ a^2/2)]

theorem signed_le {u : Vec n} (ht : 0 < t) (htr : t < r) (hz : bulk r = 0)
    (hu : Good (D t n) u s) (h : Valid n K) :
    s + 1 < K := by
  obtain ⟨v,b,hv,hb⟩ := negative_of_zero (ht.trans htr) hz n
  have hK : 0 < K := zero_lt_one.trans_le h.1
  have hq : 0 < 1 + odds v := pos_of_mul_pos_right
    (by linarith only [mode_identity (ht.trans htr) hv,ground_ge (ht.trans htr) hv,
      ht,htr] : 0 < r*(1+odds v)) (ht.trans htr).le
  linarith only [mode_identity ht hu,mul_le_mul_of_nonneg_left (line_bound ht htr hu hv h) ht.le,
    mul_lt_mul_of_pos_right htr (mul_pos hK hq),mul_lt_mul_of_pos_left
      (show r*(1+odds v)<1 by linarith only [mode_identity (ht.trans htr) hv,hb]) hK]

theorem density_bound (ht : 0 < t) (htr : t < r) (hz : bulk r = 0) (h : Valid n K) :
    ((n:ℝ)+1)*bulk t ≤ 5*(1/(2+t))^2*K^2 := by
  obtain ⟨u,s,hu⟩ := exists_good (site ht n).dsym (site ht n).neg (site ht n).conn
  have hs : |s| ≤ K := by
    apply abs_le.mpr
    constructor
    · linarith only [ground_ge ht hu,h.1,ht]
    · linarith only [signed_le ht htr hz hu h]
  have hh : 3*s^2+7 ≤ 10*K^2 := by
    nlinarith only [sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2,h.1]
  linarith only [ground_bound ht hu,mul_le_mul_of_nonneg_left hh (sq_nonneg (1/(2+t)))]

end
end Theory.KitaevCut.PinRow
