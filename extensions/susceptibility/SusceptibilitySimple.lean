import SusceptibilityUniform

/-!
# Simplicity at a disconnected boundary

At coefficient zero the square splits. The reversed block lies strictly
above the minimum. The ordinary block has a unique nonnegative unit
ground vector by connectivity.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem unique_vector {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {f v : ι → ℝ} (hn : Neg A) (hc : Conn A)
    (hf : ∀ i, 0 < f i) (hv : 0 ≤ v) (hfa : A *ᵥ f = s • f)
    (hva : A *ᵥ v = s • v) (hfu : f ⬝ᵥ f = 1) (hvu : v ⬝ᵥ v = 1) :
    v = f := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => v i/f i)
    Finset.univ_nonempty
  let c := v i/f i
  have h : v - c • f = 0 := by
    by_contra ne
    have a : ∀ j, 0 ≤ (v - c • f) j := fun j =>
      sub_nonneg.mpr ((le_div_iff₀ (hf j)).mp (hi j (Finset.mem_univ _)))
    have b : A *ᵥ (v - c • f) = s • (v - c • f) := by
      rw [mulVec_sub,mulVec_smul,hfa,hva,smul_sub,smul_comm c]
    have he := pos_of_nonneg hn hc a ne b i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,c,div_mul_cancel₀ _ (hf i).ne',
      sub_self,lt_self_iff_false] at he
  rw [sub_eq_zero.mp h,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hfu] at hvu
  have h0 : 0 ≤ c := div_nonneg (hv i) (hf i).le
  have h1 : c = 1 := by nlinarith only [h0,hvu]
  rw [sub_eq_zero.mp h,h1,one_smul]

def partL {n : ℕ} (v : Cube (n+1) → ℝ) : Cube n → ℝ := v ∘ Sum.inl
def partR {n : ℕ} (v : Cube (n+1) → ℝ) : Cube n → ℝ := v ∘ Sum.inr

theorem partL_sq (ht : 0 < t) (v : Cube (n+2) → ℝ) :
    partL ((insertSite t r (n+1) * insertSite t r (n+1)) *ᵥ v) =
      (arm t (n+1) * arm t (n+1)) *ᵥ partL v + r^2 • partL v -
        (2*r) • (T (n+1) *ᵥ partR v) := by
  rw [insertSite]
  erw [P_sq (endpoint ht n),fromBlocks_mulVec]
  erw [partL,Sum.elim_comp_inl]
  simp only [partL,partR,div_mul_cancel₀ _ ht.ne',
    add_mulVec,smul_mulVec,one_mulVec,neg_smul,neg_mulVec,sub_eq_add_neg]
  rfl

theorem partR_sq (ht : 0 < t) (v : Cube (n+2) → ℝ) :
    partR ((insertSite t r (n+1) * insertSite t r (n+1)) *ᵥ v) =
      mass t n *ᵥ partR v + (value t n ^ 2 + r^2) • partR v -
        (2*r) • (T (n+1) *ᵥ partL v) := by
  rw [insertSite]
  erw [P_sq (endpoint ht n),fromBlocks_mulVec]
  erw [partR,Sum.elim_comp_inr]
  simp only [partL,partR,div_mul_cancel₀ _ ht.ne',
    mass,shifted,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec]
  have bal (A B w f : Cube (n+1) → ℝ) :
      (-(2*r)) • f + (A + B + r^2 • w) =
        A - value t n ^ 2 • w + B + (value t n ^ 2 + r^2) • w - (2*r) • f := by
    module
  exact bal ((arm t (n+1) * arm t (n+1)) *ᵥ partR v)
    ((4:ℝ) • ((1+t) • partR v - J (n+1) *ᵥ partR v)) (partR v) (T (n+1) *ᵥ partL v)

theorem zero_unique (ht : 0 < t) {v : Cube (n+2) → ℝ} (hv : 0 ≤ v)
    (hvu : v ⬝ᵥ v = 1)
    (he : (insertSite t 0 (n+1) * insertSite t 0 (n+1)) *ᵥ v = value t n ^ 2 • v) :
    v = Sum.elim (u t n) 0 := by
  have a := partR_sq (r := 0) ht v
  rw [he,show partR (value t n ^ 2 • v) = value t n ^ 2 • partR v from rfl] at a
  have b : mass t n *ᵥ partR v = 0 := by
    simpa using (show mass t n *ᵥ partR v + value t n ^ 2 • partR v =
      value t n ^ 2 • partR v by simpa using a.symm)
  have hr : partR v = 0 := mulVec_injective_iff_isUnit.mpr
    ((mass t n).isUnit_iff_isUnit_det.mpr (invertible (mass_low ht n) (by positivity)))
    (by rw [b,mulVec_zero])
  have hl : partL v = u t n := by
    have hs := endpoint ht n
    have hg := ground ht n
    apply unique_vector (v := partL v) hs.neg hs.conn (hg.pos hs.neg hs.conn)
      (fun i => hv (Sum.inl i)) hg.sq _ hg.unit
    · erw [dot_sum] at hvu
      change partL v ⬝ᵥ partL v + partR v ⬝ᵥ partR v = 1 at hvu
      simpa only [hr,dotProduct_zero,add_zero] using hvu
    · have a := partL_sq (r := 0) ht v
      rw [he,show partL (value t n ^ 2 • v) = value t n ^ 2 • partL v from rfl] at a
      simpa using a.symm
  ext (i|i)
  · exact congrFun hl i
  · exact congrFun hr i

end
end Theory.KitaevCut.Susceptibility
