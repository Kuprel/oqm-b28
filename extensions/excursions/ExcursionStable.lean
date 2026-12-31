import ExcursionContraction

/-!
# A strict contraction driven by a converging input
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Excursions
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem driven_zero {E D : ℕ → ℝ} (hE : ∀ i, 0 ≤ E i) (hq : 0 ≤ r) (hr : r < 1)
    (hD : Tendsto D atTop (𝓝 0)) (h : ∀ i, E (i+1) ≤ r * E i + D i) :
    Tendsto E atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun i =>
    hb.trans_le (hE i),?_⟩
  intro b hb
  have ht : 0 < (1-r)*(b/2) := mul_pos (sub_pos.mpr hr) (half_pos hb)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hD).2 _ ht)
  have hu (k : ℕ) : E (N+k) ≤ b/2 + r^k * E N := by
    induction k with
    | zero => rw [Nat.add_zero,pow_zero,one_mul]; exact le_add_of_nonneg_left (half_pos hb).le
    | succ k ih =>
      rw [← Nat.add_assoc,pow_succ']
      linarith only [h (N+k),mul_le_mul_of_nonneg_left ih hq,
        hN (N+k) (Nat.le_add_right _ _)]
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hr).mul
    (tendsto_const_nhds (x := E N))
  rw [zero_mul] at hp
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp hp).2 _ (half_pos hb))
  filter_upwards [eventually_ge_atTop (N+K)] with i hi
  have h' := hu (i-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ i)] at h'
  linarith only [h',hK (i-N) (by omega)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

theorem driven_step (hs : Aᵀ = A) (hp : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (hb : 0 < b) (ha : b < a) (ht : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ b * (v ⬝ᵥ v))
    {v w d : ι → ℝ} (he : A *ᵥ v = a • w - d) :
    w ⬝ᵥ w ≤ b/a * (v ⬝ᵥ v) + (d ⬝ᵥ d)/(a*(a-b)) := by
  have h := (shrink hs hp hb ht v).trans (mul_le_mul_of_nonneg_left (ht v) hb.le)
  rw [he] at h
  have ht' := dot_self_nonneg ((a-b) • w - d)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm d w] at h ht'
  have hm := hb.trans ha
  have hn := sub_pos.mpr ha
  field_simp
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left h hn.le,mul_nonneg hm.le ht']

theorem driven_limit (hs : Aᵀ = A) (hp : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (hb : 0 < b) (ha : b < a) (ht : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ b * (v ⬝ᵥ v))
    {X Y : ℕ → ι → ℝ} {f g : ι → ℝ}
    (he : ∀ i, A *ᵥ Y i + X i = a • Y (i+1)) (hg : A *ᵥ g + f = a • g)
    (hf : Tendsto X atTop (𝓝 f)) : Tendsto Y atTop (𝓝 g) := by
  let D := fun i => X i - f
  let E := fun i => Y i - g
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [sub_self] using hf.sub (tendsto_const_nhds (x := f))
  have hm := hb.trans ha
  have hd := (dot_limit hD hD).div_const (a*(a-b))
  rw [dotProduct_zero,zero_div] at hd
  have hz : Tendsto (fun i => E i ⬝ᵥ E i) atTop (𝓝 0) := by
    apply driven_zero (fun _ => dot_self_nonneg _) (div_nonneg hb.le hm.le)
      ((div_lt_one hm).mpr ha) hd
    intro i
    apply driven_step hs hp hb ha ht
    rw [show E i = Y i - g from rfl,mulVec_sub,show E (i+1) = Y (i+1) - g from rfl,
      smul_sub,← he,← hg,show D i = X i - f from rfl]
    abel
  refine tendsto_pi_nhds.mpr fun j => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [(tendsto_order.mp hz).2 _ (pow_pos hε 2)] with i hi
  rw [Real.dist_eq]
  change |E i j| < ε
  nlinarith only [(component (E i) j).trans_lt hi,sq_abs (E i j),hε]

end
end Theory.KitaevCut.Excursions
