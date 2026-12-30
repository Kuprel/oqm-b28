import ProductMinimum

/-!
# Invariance and positive overlap imply membership
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A H T : Matrix ι ι ℝ} {u v w : ι → ℝ} {L : Set (ι → ℝ)}

structure Stable (T : Matrix ι ι ℝ) (L : Set (ι → ℝ)) : Prop where
  closed : IsClosed L
  add : ∀ {v w}, v ∈ L → w ∈ L → v + w ∈ L
  scale : ∀ {v} {c : ℝ}, 0 ≤ c → v ∈ L → c • v ∈ L
  step : ∀ {v}, v ∈ L → T *ᵥ v ∈ L

theorem norm_comparison (hl : Stable T L) (hw : w ∈ L)
    (hx : 0 < a) (hp : 0 < u ⬝ᵥ v) (he : u ⬝ᵥ w = a * (u ⬝ᵥ v))
    (hm : ∀ y ∈ L, y ⬝ᵥ y = 1 → u ⬝ᵥ y ≤ u ⬝ᵥ v) : a^2 ≤ w ⬝ᵥ w := by
  have hz : 0 < w ⬝ᵥ w := by
    refine lt_of_le_of_ne (dot_self_nonneg w) fun e => ?_
    have h := dot_self_eq_zero' e.symm
    rw [h,dotProduct_zero] at he
    exact (mul_pos hx hp).ne he
  have hr := Real.sqrt_pos.mpr hz
  have hg := hm _ (hl.scale (inv_pos.mpr hr).le hw) (by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt hz.le,inv_mul_cancel₀ hz.ne'])
  rw [dotProduct_smul,smul_eq_mul,he,inv_mul_le_iff₀ hr] at hg
  have h := (mul_le_mul_iff_left₀ hp).mp hg
  exact (pow_le_pow_left₀ hx.le h 2).trans_eq (Real.sq_sqrt hz.le)

theorem maximizing_kernel (hs : Hᵀ = H) (hp : ∀ y, 0 ≤ y ⬝ᵥ (H *ᵥ y))
    (hu : H *ᵥ u = 0) (hl : Stable (d • 1 - H) L)
    (hv : v ∈ L) (hv' : v ⬝ᵥ v = 1) (huv : 0 < u ⬝ᵥ v)
    (hm : ∀ y ∈ L, y ⬝ᵥ y = 1 → u ⬝ᵥ y ≤ u ⬝ᵥ v) : H *ᵥ v = 0 := by
  apply vanish hs hp
  apply neg_nonneg.mp
  let w := H *ᵥ v
  apply slope (d := max d 1) (c := -(w ⬝ᵥ w))
  intro x hx
  have hx' := le_trans (le_max_left _ _) hx
  have h : x • v - w ∈ L := by
    have hz := hl.add (hl.scale (sub_nonneg.mpr hx') hv) (hl.step hv)
    rw [sub_mulVec,smul_mulVec,one_mulVec,← add_sub_assoc,← add_smul,sub_add_cancel] at hz
    exact hz
  have he : u ⬝ᵥ (x • v - w) = x*(u ⬝ᵥ v) := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,show u ⬝ᵥ w = 0 from
      (symm_dot hs u v).trans (by rw [hu,zero_dotProduct]),sub_zero]
  have hk := norm_comparison hl h (by linarith [le_trans (le_max_right _ _) hx] : 0 < x)
    huv he hm
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    hv',dotProduct_comm w v] at hk
  change -(w ⬝ᵥ w) ≤ 2*x * -(v ⬝ᵥ w)
  linarith


theorem contains [Nonempty ι] (hs : Hᵀ = H) (hp : ∀ y, 0 ≤ y ⬝ᵥ (H *ᵥ y))
    (hn : Neg H) (hc : Conn H) (hpos : ∀ i, 0 < u i) (hu : H *ᵥ u = 0)
    (hu' : u ⬝ᵥ u = 1) (hl : Stable (d • 1 - H) L)
    (hw : w ∈ L) (hw' : w ⬝ᵥ w = 1) (hover : 0 < u ⬝ᵥ w) : u ∈ L := by
  have compact := (sphere_compact (ι := ι)).inter_right hl.closed
  have cont : Continuous (fun y : ι → ℝ => u ⬝ᵥ y) := by unfold dotProduct; fun_prop
  obtain ⟨v,⟨hv',hv⟩,hm⟩ := compact.exists_isMaxOn ⟨w,hw',hw⟩ cont.continuousOn
  have hy : ∀ y ∈ L, y ⬝ᵥ y = 1 → u ⬝ᵥ y ≤ u ⬝ᵥ v := fun _ h₁ h₂ => hm ⟨h₂,h₁⟩
  have hvu := hover.trans_le (hy _ hw hw')
  change v ⬝ᵥ v = 1 at hv'
  have hz := maximizing_kernel hs hp hu hl hv hv' hvu hy
  obtain ⟨a,rfl⟩ := proportional hn hc hpos hu hz
  rw [dotProduct_smul,smul_eq_mul,hu',mul_one] at hvu
  have := hl.scale (inv_pos.mpr hvu).le hv
  rwa [inv_smul_smul₀ hvu.ne'] at this

theorem ground [Nonempty ι] (hs : Aᵀ = A) (hn : Neg (A*A)) (hc : Conn (A*A))
    (hg : Good A u s) (hl : Stable (d • 1 - A*A) L)
    (hw : w ∈ L) (hw' : w ⬝ᵥ w = 1) (hover : 0 < u ⬝ᵥ w) : u ∈ L := by
  let B : Matrix ι ι ℝ := A*A - s^2 • 1
  have hb : Bᵀ = B := by rw [show B = A*A - s^2 • 1 from rfl,transpose_sub,transpose_mul,hs,
    transpose_smul,transpose_one]
  have he : B *ᵥ u = 0 := by
    rw [show B = A*A - s^2 • 1 from rfl,sub_mulVec,hg.sq,smul_mulVec,one_mulVec,sub_self]
  have hq : ∀ y, 0 ≤ y ⬝ᵥ (B *ᵥ y) := by
    intro y
    rw [show B = A*A - s^2 • 1 from rfl,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,← q_eq hs]
    exact sub_nonneg.mpr (hg.least y)
  have hn' : Neg B := by
    intro i j hij
    simpa [B,Matrix.one_apply,hij] using hn i j hij
  have hc' : Conn B := by
    intro S h h'
    refine hc S h fun i hi j hij => ?_
    by_cases e : i = j
    · exact e ▸ hi
    · exact h' i hi j (by simpa [B,Matrix.one_apply,e] using hij)
  apply contains (d := d-s^2) hb hq hn' hc' (hg.pos hn hc) he hg.unit _ hw hw' hover
  rw [show (d-s^2) • (1 : Matrix ι ι ℝ) - B = d • 1 - A*A from by unfold B; rw [sub_smul]; abel]
  exact hl

end
end Theory.KitaevCut.Products
