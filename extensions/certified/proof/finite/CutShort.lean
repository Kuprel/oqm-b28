import CutFinite

/-!
# The two-bit cut and a ring bound independent of the size

The first two free bits suffice for a uniform quantitative estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Reflection
open Matrix Set KitaevLimit UnsolvedTargets.Kitaev
noncomputable section
variable {e α E s : ℝ} {n : ℕ}

def witness : Cube 2 → ℝ :=
  Sum.elim (Sum.elim (fun _ : Unit => Real.sqrt 3+2) (fun _ : Unit => Real.sqrt 3))
    (fun _ => 1)

theorem witness_pos (i) : 0 < witness i := by
  rcases i with (i|i)
  · rcases i with (i|i)
    · change 0 < Real.sqrt 3+2
      positivity
    · change 0 < Real.sqrt 3
      positivity
  · exact one_pos

theorem witness_eigen (e : ℝ) : D e 2 *ᵥ witness = (Real.sqrt 3*e-1) • witness := by
  let W : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) → ℝ :=
    Sum.elim (Sum.elim (fun _ => Real.sqrt 3+2) (fun _ => Real.sqrt 3)) (fun _ => 1)
  let B : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := P e 1 ((e-1) • (1 : Matrix Unit Unit ℝ)) 1
  let X : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := fromBlocks 0 1 1 0
  have h : P e 1 B X *ᵥ W = (Real.sqrt 3*e-1) • W := by
    funext i
    rcases i with ((i|i)|(i|i)) <;> cases i <;>
      simp [W, P, B, X, mulVec, dotProduct, Fintype.sum_sum_type] <;>
      nlinarith [congrArg (e * ·) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  exact h

theorem two (he : 0 < e) {u : Cube 2 → ℝ} (hu : Good (D e 2) u s) :
    s = Real.sqrt 3*e-1 :=
  eig_unique (site he 2).dsym witness_pos hu.nonneg hu.ne (witness_eigen e) hu.eig |>.symm

theorem from_two (he : 0 < e) {u : Cube (n+2) → ℝ} (hu : Good (D e (n+2)) u s) :
    Real.sqrt 3*e-1 ≤ s := by
  have ex (m : ℕ) := exists_good (site he m).dsym (site he m).neg (site he m).conn
  choose v r h using ex
  have mono := signed_strictMono he (s := r) fun m => ⟨v m,h m⟩
  have hn := site he (n+2)
  have eq := eig_unique hn.dsym ((h _).pos hn.neg hn.conn) hu.nonneg hu.ne (h _).eig hu.eig
  rw [← eq, ← two he (h 2)]
  exact mono.monotone (by omega)

theorem bound (he : 0 < e) (ha : α ∈ Ioo (0:ℝ) (1/2)) (hr : 1-α = α*(1+e))
    (hn : NegativeAt e (n+2)) (hE : ground (n+3) α E) :
    0 < E ∧ E < (3*α^2 + (α-Real.sqrt 3*(1-2*α))^2)/2 := by
  obtain ⟨u,s,hu,hs⟩ := hn
  obtain ⟨hp,hle⟩ := ring_trial he ha hr hu hs hE
  refine ⟨hp, hle.trans_le ?_⟩
  have b := from_two he hu
  have le : s^2 ≤ (Real.sqrt 3*e-1)^2 := by nlinarith
  have eq : α-Real.sqrt 3*(1-2*α) = -α*(Real.sqrt 3*e-1) := by
    rw [show 1-2*α = α*e by linarith]
    ring
  rw [eq, mul_pow, neg_sq]
  linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg α)]

theorem uniform (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hE : ground (n+3) α E) :
    0 < E ∧ E < (3*α^2 + (α-Real.sqrt 3*(1-2*α))^2)/2 := by
  let e := (1-2*α)/α
  have he : 0 < e := div_pos (by linarith [ha.2]) ha.1
  have hr : 1-α = α*(1+e) := by
    unfold e
    field_simp [ha.1.ne']
    ring
  have hb : bulk e = 0 := by
    have h : 1/(2+e) = α := (div_eq_iff (by positivity : 2+e ≠ 0)).mpr (by linarith)
    rwa [bulk, h]
  exact bound he ha hr (negative_of_zero he hb _) hE

/-- A rational ceiling at the explicit coupling and for all smaller zeros. -/
theorem ceiling (ha : 0 < α) (hb : α ≤ 100000/212943) (hz : densityE α = 0)
    (hE : ground (n+3) α E) : 0 < E ∧ E < 0.397169 := by
  have ha' : α ∈ Ioo (0:ℝ) (1/2) := ⟨ha, by linarith⟩
  obtain ⟨hp,hlt⟩ := uniform ha' hz hE
  refine ⟨hp,hlt.trans_le ?_⟩
  have hr : 1.73205 ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have pos : 0 ≤ α-Real.sqrt 3*(1-2*α) := by
    have hz' : bulk ((1-2*α)/α) = 0 := by
      rw [bulk, show 1/(2+(1-2*α)/α) = α by field_simp; ring]
      exact hz
    have he : 0 < (1-2*α)/α := div_pos (by linarith) ha
    obtain ⟨v,s,hv,hs⟩ := negative_of_zero he hz' 2
    rw [two he hv, ← mul_div_assoc] at hs
    linarith [(div_lt_iff₀ ha).mp (sub_neg.mp hs)]
  have ub : α-Real.sqrt 3*(1-2*α) ≤ 100000/212943-1.73205*(1-2*(100000/212943)) := by
    linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ 1-2*α by linarith)]
  linarith only [sq_le_sq' (by linarith : -(100000/212943) ≤ α) hb, pow_le_pow_left₀ pos ub 2]

end
end Theory.KitaevCut.Reflection

