import Kitaev.Cut.Doubling
import Kitaev.Cut.Sector
import Kitaev.Cut.Roots

/-!
# Positive density from one finite signed eigenvalue

Double a finite witness k times. Its squared norm on a positive ground
vector grows at least as 2^k. The two omitted end terms have bounded
norm independently of k, so restoring them preserves the limiting
lower bound per site.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set KitaevLimit KitaevPauli
noncomputable section
variable {e α s : ℝ} {m : ℕ}

private theorem iterate_test {c : ℝ} {H W R S : Join.Mat m}
    (h : Join.Test e s c H W R S) (k : ℕ) :
    ∃ n : ℕ, n+1 = 2^k * (m+1) ∧
      ∃ G B U V : Join.Mat n, Join.Test e s (2^k*c) G B U V := by
  induction k with
  | zero => exact ⟨m, by simp, H,W,R,S, by simpa using h⟩
  | succ k ih =>
    obtain ⟨n,hn,G,B,U,V,ht⟩ := ih
    obtain ⟨G',U',V',hd⟩ := ht.double
    refine ⟨n+1+n, ?_, G',Join.twice B,U',V',?_⟩
    · rw [pow_succ', mul_assoc, ← hn]; omega
    · rwa [pow_succ', mul_assoc]

private theorem add_ends (he : 0 < e) (u : Cube m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t * q (D e m) u ≤ (1+t) * (q (A e m) u + 4 * t * (u ⬝ᵥ u)) := by
  let x := A e m *ᵥ u
  let y := T m *ᵥ u + L m *ᵥ u
  have d : D e m *ᵥ u = x - y := by
    unfold x y A
    rw [add_mulVec, add_mulVec]; abel
  have low := dot_self_nonneg (T m *ᵥ u - L m *ᵥ u)
  have hi : y ⬝ᵥ y ≤ 4 * (u ⬝ᵥ u) := by
    unfold y
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      unit_image (site he m).tsym (site he m).tsq, unit_image (L_symm m) (L_sq m)] at low ⊢
    linarith
  have good := dot_self_nonneg (x + t • y)
  rw [q, d, q]
  change t * ((x-y) ⬝ᵥ (x-y)) ≤ (1+t) * (x ⬝ᵥ x + 4*t*(u ⬝ᵥ u))
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at good ⊢
  linarith only [good, mul_le_mul_of_nonneg_left hi (show 0 ≤ t*(1+t) by positivity)]

private theorem large_cut (he : 0 < e) (ha : 1-α = α*(1+e))
    {b t : ℝ} (ht : 0 ≤ t)
    (hl : ∀ v : Cube m → ℝ, b * (v ⬝ᵥ v) ≤ q (D e m) v) :
    t * (α^2/2) * b ≤ (1+t) * (cutE α (m+1) + 2*t*α^2) := by
  obtain ⟨u,hu,hq⟩ := cut_attained he ha m
  have pos := (dot_self_nonneg u).lt_of_ne fun h => hu (dot_self_eq_zero' h.symm)
  apply (mul_le_mul_iff_left₀ pos).mp
  have l := (mul_le_mul_of_nonneg_left (hl u) ht).trans (add_ends he u ht)
  have r := mul_le_mul_of_nonneg_left l (show 0 ≤ α^2/2 by positivity)
  linarith only [r, congrArg (fun x => (1+t)*x) hq]

theorem density_of_test (he : 0 < e) (ha : α ∈ Icc 0 (1/2 : ℝ)) (hr : 1-α = α*(1+e))
    (hs : 0 < s) {c : ℝ} {H W R S : Join.Mat m} (h : Join.Test e s c H W R S) :
    α^2 / 2 * s^2 * c ≤ ((m:ℝ)+1) * densityE α := by
  have step (t : ℝ) (ht : 0 ≤ t) :
      t * (α^2/2 * s^2 * c) ≤ (1+t) * (((m:ℝ)+1) * densityE α) := by
    by_contra! bad
    let b := t * (α^2/2 * s^2 * c) - (1+t) * (((m:ℝ)+1) * densityE α)
    have pos : 0 < b := sub_pos.mpr bad
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
      ((1+t) * (Real.sqrt 2 * α + 2*t*α^2) / b) (by norm_num : (1:ℝ) < 2)
    obtain ⟨n,hn,_,_,_,_,test⟩ := iterate_test h k
    have l := large_cut he hr ht (test.lower he hs)
    have r := (cut_bounds ha (n := n+1) (by omega)).1
    rw [hn] at r l
    push_cast at r
    have g := (div_lt_iff₀ pos).mp hk
    unfold b at g
    linarith only [g,l,mul_le_mul_of_nonneg_left r (show 0 ≤ 1+t by positivity),
      mul_nonneg (show 0 ≤ 1+t by positivity) (sq_nonneg α)]
  by_contra! bad
  let v := ((m:ℝ)+1) * densityE α
  have hv : 0 ≤ v := mul_nonneg (by positivity) (density_nonneg ha)
  have pos : 0 < α^2/2*s^2*c - v := sub_pos.mpr bad
  have l := step ((v+1)/(α^2/2*s^2*c-v)) (by positivity)
  have g := div_mul_cancel₀ (v+1) pos.ne'
  unfold v at g l
  linarith only [l,g]

end
end Theory.KitaevCut

/-!
# A finite sign criterion for positive energy density

The sign is taken on the positive ground vector of D². A zero at any
finite length is already on the positive-density side of the transition.
-/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set Filter KitaevLimit
noncomputable section

variable {e α s : ℝ} {n : ℕ}

theorem positive_of_signed (ha : 0 < α) (hb : α < 1/2) (he : e = (1-2*α)/α)
    {u : Cube n → ℝ} (hu : Good (D e n) u s) (hs : 0 ≤ s) : 0 < densityE α := by
  have ep : 0 < e := by rw [he]; exact div_pos (by linarith) ha
  have h := site ep (n+1)
  obtain ⟨v,t,hv⟩ := exists_good h.dsym h.neg h.conn
  have ht := hs.trans_lt (signed_step (site ep n) ep hu hv)
  obtain ⟨c,hc,_,_,_,_,test⟩ := Join.initial ep hv
  have hr : 1-α = α*(1+e) := by rw [he]; field_simp; ring
  have bound := density_of_test ep ⟨ha.le,hb.le⟩ hr ht test
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) bound) (by positivity)

/-- There is no finite zero mode at a zero of the bulk density. -/
theorem positive_of_singular (ha : 0 < α) (hb : α < 1/2) (he : e = (1-2*α)/α)
    (hr : (D e n).det = 0) : 0 < densityE α := by
  have ep : 0 < e := by rw [he]; exact div_pos (by linarith) ha
  have h := site ep n
  obtain ⟨u,s,hu⟩ := exists_good h.dsym h.neg h.conn
  apply positive_of_signed ha hb he hu
  exact (zero_of_singular hr hu).ge

/-- Parameterization by ε. -/
def bulk (e : ℝ) : ℝ := densityE (1/(2+e))

theorem bulk_pos_of_root (he : 0 < e) (hr : (D e n).det = 0) : 0 < bulk e := by
  have ha : 0 < 1/(2+e) := by positivity
  have hb : 1/(2+e) < 1/2 := (div_lt_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)
  exact positive_of_singular ha hb (by field_simp; ring) hr

/-- Strict negativity is necessary at every size, including the smallest one. -/
def NegativeAt (e : ℝ) (n : ℕ) : Prop := ∃ u s, Good (D e n) u s ∧ s < 0

theorem negative_of_zero (he : 0 < e) (hz : bulk e = 0) (n : ℕ) : NegativeAt e n := by
  have h := site he n
  obtain ⟨u,s,hu⟩ := exists_good h.dsym h.neg h.conn
  refine ⟨u,s,hu,lt_of_not_ge fun hs => ?_⟩
  have ha : 0 < 1/(2+e) := by positivity
  have hb : 1/(2+e) < 1/2 := (div_lt_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)
  exact (positive_of_signed ha hb (by field_simp; ring) hu hs).ne' hz

theorem zero_iff_negative (he : 0 < e) (hu : e < 1) :
    bulk e = 0 ↔ ∀ n, NegativeAt e n := by
  refine ⟨negative_of_zero he, fun h => ?_⟩
  have ha : 1/3 < 1/(2+e) := (lt_div_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)
  have hb : 1/(2+e) < 1/2 := (div_lt_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)
  apply density_zero_of_trials ha hb
  rw [show (1-2*(1/(2+e)))/(1/(2+e)) = e by field_simp; ring]
  intro n
  obtain ⟨u,s,good,neg⟩ := h n
  refine ⟨u,good.unit,?_⟩
  rw [q_eq (site he n).dsym, good.sq, dotProduct_smul, good.unit, smul_eq_mul, mul_one]
  nlinarith [ground_ge he good]

theorem eventually_not_negative (he : 0 < e) (hu : e < 1) (hp : 0 < bulk e) :
    ∀ᶠ n in atTop, ¬ NegativeAt e n := by
  have neg := mt (zero_iff_negative he hu).mpr hp.ne'
  obtain ⟨n,hn⟩ := not_forall.mp neg
  have ex (m : ℕ) := exists_good (site he m).dsym (site he m).neg (site he m).conn
  choose u s h using ex
  have mono := signed_strictMono he (s := s) fun m => ⟨u m,h m⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  rintro ⟨w,r,hw,hr⟩
  have eq := eig_unique (site he m).dsym ((h m).pos (site he m).neg (site he m).conn)
    hw.nonneg hw.ne (h m).eig hw.eig
  exact hn ⟨u n,s n,h n,(mono.monotone hm).trans_lt (eq.trans_lt hr)⟩

end
end Theory.KitaevCut
