import ProofAudit
import Zero
import Kitaev.Cut.Transitions
import Kitaev.Modulus

/-!
# Finite determinant tests for a return to positive density

Run the upper certificate check to compile this file. For a determinant
on m = n+1 free bits the cut has N = n+2 sites. At a single size the
spacing of the roots bounds every rise after a zero. The final theorem
gives an equivalent condition for a single transition.
-/

set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set Filter KitaevLimit KitaevPauli KitaevBlock
open scoped ComplexOrder Topology
noncomputable section

variable {e α s : ℝ} {n : ℕ}

private theorem end_cancel (n : ℕ) :
    T (n+1) * L (n+1) = -(L (n+1) * T (n+1)) := by
  change (fromBlocks 0 1 1 0 * fromBlocks (L n) 0 0 (-L n) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) =
    -(fromBlocks (L n) 0 0 (-L n) * fromBlocks 0 1 1 0)
  erw [fromBlocks_multiply, fromBlocks_multiply]
  ext (x|x) (y|y) <;> simp

/-- On the positive ground vector, both end expectations are nonnegative.
Reflection gives this even at the end with the parity signs. -/
private theorem negative_trial (he : 0 < e) {u : Cube (n+1) → ℝ}
    (hu : Good (D e (n+1)) u s) (hs : s < 0) :
    q (A e (n+1)) u < 3 := by
  have st := site he (n+1)
  have ht : Join.NN (T (n+1)) := st.tpos
  obtain ⟨_,h⟩ := Join.exists_dual e (n+1)
  have t := mul_nonpos_of_nonpos_of_nonneg hs.le (ht.expect hu.nonneg)
  have l := mul_nonpos_of_nonpos_of_nonneg hs.le (h.expect he hu ht h.right)
  have g : s^2 < 1 := by
    have a : -1 < s := by linarith only [he,ground_ge he hu]
    nlinarith only [a,hs]
  have cancel : T (n+1) *ᵥ u ⬝ᵥ (L (n+1) *ᵥ u) = -(L (n+1) *ᵥ u ⬝ᵥ (T (n+1) *ᵥ u)) := by
    rw [← symm_dot st.tsym, ← symm_dot (L_symm _), mulVec_mulVec, mulVec_mulVec,
      end_cancel, neg_mulVec, dotProduct_neg]
  rw [q, A, add_mulVec, add_mulVec, hu.eig]
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    unit_image st.tsym st.tsq, unit_image (L_symm _) (L_sq _), hu.unit,
    ← symm_dot st.tsym u u, ← symm_dot (L_symm _) u u]
  linarith only [g,t,l,cancel]

/-- A single negative signed eigenvalue bounds the thermodynamic density. -/
theorem NegativeAt.finite_bound (he : 0 < e) (hn : NegativeAt e (n+1)) :
    ((n:ℝ)+2) * bulk e < 2 * (1/(2+e))^2 := by
  let α := 1/(2+e)
  have ha : 0 < α := by unfold α; positivity
  have hb : α ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)
  have hr : 1-α = α*(1+e) := by unfold α; field_simp; ring
  obtain ⟨u,s,hu,hs⟩ := hn
  have norm := negative_trial he hu hs
  have estimate := (cut_bottom (n+1) α).1.dotProduct_mulVec_nonneg (cast (n+1) u)
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star,
    energy, smul_mulVec, dotProduct_smul, nsq_mulVec (block_herm _ _), smul_eq_mul, smul_eq_mul,
    block_link hr, nsq_smul, nsq_cast, nsq_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, pow_two (sgn _), sgn_sq, one_mul, hu.unit] at estimate
  have r := (Complex.le_def.mp estimate).1
  simp [pow_two] at r
  have hd := (cut_bounds ⟨ha.le,hb⟩ (n := n+1+1) (by omega)).2
  push_cast at hd
  unfold q at norm
  change ((n:ℝ)+2) * densityE α < 2 * α^2
  linarith only [hd,r,mul_lt_mul_of_pos_left norm (sq_pos_of_pos ha)]

/-- In the reciprocal coupling variable this function is 1-Lipschitz. -/
def amplitude (e : ℝ) := (2+e) * Real.sqrt (2 * bulk e)

theorem amplitude_compare {z : ℝ} (he : 0 < e) (hz : 0 < z) :
    |amplitude e - amplitude z| ≤ |e-z| := by
  have mem {x : ℝ} (hx : 0 < x) : 1/(2+x) ∈ Ioc (0:ℝ) (1/2) :=
    ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2+x)).mpr (by linarith)⟩
  have h := density_reciprocal (mem he) (mem hz)
  simpa only [amplitude, bulk, div_eq_mul_inv, one_mul, inv_inv, add_sub_add_left_eq_sub,
    mul_comm (Real.sqrt _) (2+e), mul_comm (Real.sqrt _) (2+z)] using h

private theorem amplitude_sq (he : 0 < e) (n : ℕ) :
    (Real.sqrt ((n:ℝ)+2) * amplitude e)^2 =
      (2+e)^2 * (2 * (((n:ℝ)+2) * bulk e)) := by
  have mem : 1/(2+e) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2+e)).mpr (by linarith)⟩
  have h : 0 ≤ bulk e := density_nonneg mem
  rw [amplitude, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  ring

theorem amplitude_root (he : 0 < e) (hr : (D e (n+1)).det = 0) :
    Real.sqrt ((n:ℝ)+2) * amplitude e ≤ Real.sqrt 3 := by
  have h := mul_le_mul_of_nonneg_left (root_energy he hr).2 (sq_nonneg (2+e))
  have i : (2+e)^2 * (3/2 * (1/(2+e))^2) = 3/2 := by field_simp
  rw [i] at h
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [amplitude_sq he, Real.sq_sqrt (by norm_num)]
  linarith only [h]

private theorem amplitude_negative (he : 0 < e) (hn : NegativeAt e (n+1)) :
    Real.sqrt ((n:ℝ)+2) * amplitude e < 2 := by
  have h := mul_lt_mul_of_pos_left (hn.finite_bound he) (sq_pos_of_pos (by positivity : 0 < 2+e))
  have i : (2+e)^2 * (2 * (1/(2+e))^2) = 2 := by field_simp
  rw [i] at h
  by_contra! bad
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) bad 2
  rw [amplitude_sq he] at sq
  linarith only [h,sq]

/-- A large value between zero and the last zero in ε forces three roots
at this size. The first two must straddle the peak with room to spare. -/
theorem roots_of_peak {d : ℝ} (he : 0 < e) (hd : e ≤ d) (hz : bulk d = 0)
    (h : 2 ≤ Real.sqrt ((n:ℝ)+2) * amplitude e) :
    ∃ a b c : ℝ, 0 < a ∧ a < e ∧ e < b ∧ b < d ∧ d < c ∧
      (D a (n+1)).det = 0 ∧ (D b (n+1)).det = 0 ∧ (D c (n+1)).det = 0 ∧
      2 * (Real.sqrt ((n:ℝ)+2) * amplitude e - Real.sqrt 3) ≤
        Real.sqrt ((n:ℝ)+2) * (b-a) := by
  have hn : ¬NegativeAt e (n+1) := fun h' => h.not_gt (amplitude_negative he h')
  have reg : (D e (n+1)).det ≠ 0 := by
    intro sing
    have bad := h.trans (amplitude_root he sing)
    nlinarith only [bad, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have sign := negative_of_zero (he.trans_le hd) hz (n+1)
  obtain ⟨ha,ra⟩ := (firstRoot_least (n+1)).1
  have la : firstRoot (n+1) ≤ e := le_of_not_gt fun z => hn (negative_before_first he z)
  have lt := la.lt_of_ne fun eq => reg (eq ▸ ra)
  obtain ⟨b,hb,rb⟩ := root_between (he.trans_le hd) he sign hn
  rw [uIcc_of_ge hd] at hb
  have eb := hb.1.lt_of_ne fun eq => reg (eq.symm ▸ rb)
  have bd := hb.2.lt_of_ne fun eq => sign.regular (eq ▸ rb)
  obtain ⟨c,hc,rc⟩ := sign.later (he.trans_le hd)
  refine ⟨_,b,c,ha,lt,eb,bd,hc.1,ra,rb,rc,?_⟩
  have left := (le_abs_self _).trans (amplitude_compare he ha)
  have right := (le_abs_self _).trans (amplitude_compare he (he.trans eb))
  rw [abs_of_nonneg (sub_nonneg.mpr la)] at left
  rw [abs_of_nonpos (sub_nonpos.mpr hb.1)] at right
  linarith only [mul_le_mul_of_nonneg_left (add_le_add left right) (Real.sqrt_nonneg ((n:ℝ)+2)),
    amplitude_root ha ra, amplitude_root (he.trans eb) rb]

/-- A test at a single size. It only uses triples of roots at that size.
The two leftmost roots of the triple must be close. The largest
positive root may be arbitrarily far from the others. -/
theorem finite_return {p C : ℝ} (hp : 0 < p) (hz : densityE p = 0)
    (hx : α ∈ Icc p (1/2 : ℝ)) (hc : 2 ≤ C)
    (close : ∀ a b c : ℝ, 0 < a → a < b → b < (1-2*p)/p → (1-2*p)/p < c →
      (D a (n+1)).det = 0 → (D b (n+1)).det = 0 → (D c (n+1)).det = 0 →
      Real.sqrt ((n:ℝ)+2) * (b-a) < 2 * (C - Real.sqrt 3)) :
    2 * ((n:ℝ)+2) * densityE α < C^2 * α^2 := by
  have ha := hp.trans_le hx.1
  have cpos : 0 < C := by linarith
  rcases hx.2.eq_or_lt with h|h
  · rw [h, density_half, mul_zero]
    positivity
  let e := (1-2*α)/α
  let d := (1-2*p)/p
  have he : 0 < e := div_pos (by linarith) ha
  have hd : e ≤ d := (div_le_div_iff₀ ha hp).mpr (by linarith [hx.1])
  have z : bulk d = 0 := by rw [bulk, of_coupling hp, hz]
  have bound : Real.sqrt ((n:ℝ)+2) * amplitude e < C := by
    by_contra! bad
    obtain ⟨a,b,c,pa,ae,eb,bd,dc,ra,rb,rc,sep⟩ := roots_of_peak he hd z (hc.trans bad)
    linarith only [bad,sep,close a b c pa (ae.trans eb) bd dc ra rb rc]
  have pos : 0 ≤ Real.sqrt ((n:ℝ)+2) * amplitude e := by unfold amplitude; positivity
  have sq := pow_lt_pow_left₀ bound pos (by decide : (2:ℕ) ≠ 0)
  rw [amplitude_sq he, bulk, of_coupling ha] at sq
  have inv : (2+e) * α = 1 := by unfold e; field_simp; ring
  calc
    _ = (2+e)^2 * (2 * (((n:ℝ)+2) * densityE α)) * α^2 := by
      linear_combination -(2 * (((n:ℝ)+2) * densityE α)) * ((2+e)*α+1) * inv
    _ < _ := mul_lt_mul_of_pos_right sq (sq_pos_of_pos ha)

/-- In particular, at most two distinct positive roots at one size bound
the height of every rise in density after a zero. -/
theorem finite_return_of_two {p : ℝ} (hp : 0 < p) (hz : densityE p = 0)
    (hx : α ∈ Icc p (1/2 : ℝ))
    (few : ∀ a b c : ℝ, 0 < a → a < b → b < c →
      (D a (n+1)).det = 0 → (D b (n+1)).det = 0 → (D c (n+1)).det ≠ 0) :
    ((n:ℝ)+2) * densityE α < 2 * α^2 := by
  have h := finite_return (n := n) hp hz hx (le_refl 2) fun a b c pa ab bd dc ra rb rc =>
    (few a b c pa ab (bd.trans dc) ra rb rc).elim
  linarith only [h]

/-- With the certified endpoints, the finite test needs only *pairs*
in the unresolved interval. A single root there is allowed. -/
theorem finite_return_in_window {p C : ℝ}
    (hp : 0.4601 < p) (hz : densityE p = 0)
    (hx : α ∈ Icc p (1/2 : ℝ)) (hc : 2 ≤ C)
    (close : ∀ a b : ℝ, 31/500 < a → a < b → b < 798/4601 →
      (D a (n+1)).det = 0 → (D b (n+1)).det = 0 →
      Real.sqrt ((n:ℝ)+2) * (b-a) < 2 * (C - Real.sqrt 3)) :
    2 * ((n:ℝ)+2) * densityE α < C^2 * α^2 := by
  have pos : 0 < p := by linarith
  have hi : (1-2*p)/p < 798/4601 := (div_lt_iff₀ pos).mpr (by linarith)
  apply finite_return (n := n) pos hz hx hc
  intro a b c pa ab bd _ ra rb _
  have lo : 31/500 ≤ rootLimit := by
    apply le_rootLimit_of_square
    intro z hz m
    exact ⟨1/1000, by norm_num, square_lower hz.1 hz.2 m⟩
  have lower := (firstRoot_least (n+1)).2 ⟨pa,ra⟩
  exact close a b ((lo.trans_lt (rootLimit_lt (n+1))).trans_le lower)
    ab (bd.trans hi) ra rb

/-- In the width criterion we may drop the largest positive root at each
size and ask for an arbitrarily small width only along a subsequence. -/
theorem single_iff_cluster {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ m ≥ N, ∀ a b c : ℝ, 0 < a → a < b → b < c →
        (D a m).det = 0 → (D b m).det = 0 → (D c m).det = 0 → b-a < δ := by
  constructor
  · intro all δ pos N
    have small := ((single_iff_width hp).mp all).eventually (Iio_mem_nhds pos)
    obtain ⟨m,hm,w⟩ := ((eventually_ge_atTop N).and small).exists
    refine ⟨m,hm,?_⟩
    intro a b c pa ab bc ra _ rc
    have lo := (firstRoot_least m).2 ⟨pa, ra⟩
    have hi := (lastRoot_greatest m).2 ⟨(pa.trans ab).trans bc, rc⟩
    exact (sub_le_sub (bc.le.trans hi) lo).trans_lt w
  intro few
  by_contra fail
  obtain ⟨x,hx,_,step⟩ := third_root hp fail
  have small := firstRoot_tendsto.eventually (Iio_mem_nhds (show rootLimit < (rootLimit+x)/2
    by linarith only [hx.1]))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small.and step)
  obtain ⟨m,hm,bound⟩ := few ((x-rootLimit)/2) (by linarith only [hx.1]) N
  obtain ⟨w,lt,y,hy,ry,gt⟩ := hN m hm
  have w' : firstRoot m < (rootLimit+x)/2 := w
  obtain ⟨pa,ra⟩ := (firstRoot_least m).1
  have bad := bound _ _ _ pa (lt.trans_le hy.1) (hy.2.trans gt) ra ry (lastRoot_greatest m).1.2
  linarith only [w',hy.1,bad]

end
end Theory.KitaevCut

#audit_theorem Theory.KitaevCut.NegativeAt.finite_bound
#audit_theorem Theory.KitaevCut.amplitude_compare
#audit_theorem Theory.KitaevCut.amplitude_root
#audit_theorem Theory.KitaevCut.roots_of_peak
#audit_theorem Theory.KitaevCut.finite_return
#audit_theorem Theory.KitaevCut.finite_return_of_two
#audit_theorem Theory.KitaevCut.finite_return_in_window
#audit_theorem Theory.KitaevCut.single_iff_cluster
