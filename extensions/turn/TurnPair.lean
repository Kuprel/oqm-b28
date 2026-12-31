import TurnSign

/-!
# The two component equations at neighboring cut lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

abbrev kept (v : Cube (n+1) → ℝ) : Cube n → ℝ := v ∘ Sum.inl
abbrev added (v : Cube (n+1) → ℝ) : Cube n → ℝ := v ∘ Sum.inr

variable {u : Cube n → ℝ} {v : Cube (n+1) → ℝ}

theorem top_bottom {ι : Type} [Fintype ι] [DecidableEq ι]
    {A L : Matrix ι ι ℝ} {w : ι ⊕ ι → ℝ} (h : P r 1 A L *ᵥ w = 0) :
    A *ᵥ (w ∘ Sum.inl) + r • (w ∘ Sum.inr) = 0 ∧
    A *ᵥ (w ∘ Sum.inr) + (2:ℝ) • (L *ᵥ (w ∘ Sum.inr)) = r • (w ∘ Sum.inl) := by
  constructor
  · funext i
    simpa [P,fromBlocks_mulVec,smul_mulVec] using congrFun h (Sum.inl i)
  · funext i
    have h₁ := congrFun h (Sum.inr i)
    simp [P,fromBlocks_mulVec,smul_mulVec,sub_mulVec,neg_mulVec] at h₁ ⊢
    linarith

theorem halves (hv : Good (D r (n+1)) v 0) :
    D r n *ᵥ kept v + r • added v = 0 ∧
    D r n *ᵥ added v + (2:ℝ) • (T n *ᵥ added v) = r • kept v := by
  exact top_bottom (A := D r n) (L := T n) (w := v) (kernel hv)

theorem gap_pair (ht : 0 < t) (hu : Good (D t n) u 0)
    (hv : Good (D r (n+1)) v 0) :
    (r-t) * ((direction n *ᵥ u) ⬝ᵥ kept v) + r * (u ⬝ᵥ added v) = 0 := by
  have e := congrArg (fun z => u ⬝ᵥ z) (halves hv).1
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_zero] at e
  have f := pairing ht hu r (kept v)
  rw [symm_dot (direction_symm n)] at f
  linarith only [e,f]

theorem added_pos (ht : 0 < t) (hr : 0 < r) (hu : Good (D t n) u 0)
    (hv : Good (D r (n+1)) v 0) : 0 < u ⬝ᵥ added v := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  exact mul_pos (hu.pos (site ht n).neg (site ht n).conn i)
    (hv.pos (site hr (n+1)).neg (site hr (n+1)).conn (Sum.inr i))

theorem rising_pair (ht : 0 < t) (htr : t < r) (hu : Good (D t n) u 0)
    (hv : Good (D r (n+1)) v 0) :
    (direction n *ᵥ u) ⬝ᵥ kept v < 0 := by
  have hr := ht.trans htr
  have ha := mul_pos hr (added_pos ht hr hu hv)
  by_contra! hn
  linarith only [gap_pair ht hu hv,ha,mul_nonneg (sub_nonneg.mpr htr.le) hn]

theorem t_pair (ht : 0 < t) (hr : 0 < r) (hu : Good (D t n) u 0)
    (hv : Good (D r (n+1)) v 0) :
    r * (u ⬝ᵥ (T n *ᵥ kept v)) + 2 * (u ⬝ᵥ (J n *ᵥ added v)) +
      (r-t) * ((direction n *ᵥ u) ⬝ᵥ (T n *ᵥ added v)) = 2*(1+r) * (u ⬝ᵥ added v) := by
  have g := site hr n
  have e := congrArg (fun M => u ⬝ᵥ (M *ᵥ added v)) g.anti
  simp only [add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec,
    dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul] at e
  have f := congrArg (fun z => u ⬝ᵥ (T n *ᵥ z)) (halves hv).2
  simp only [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul] at f
  have sq : T n *ᵥ (T n *ᵥ added v) = added v := by
    rw [mulVec_mulVec,g.tsq,one_mulVec]
  rw [sq] at f
  have h := pairing ht hu r (T n *ᵥ added v)
  rw [symm_dot (direction_symm n)] at h
  linarith only [e,f,h]

end
end Theory.KitaevCut.Turn
