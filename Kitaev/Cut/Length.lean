import Kitaev.Cut.Cube

/-! Strict growth in the length, for fixed positive ε. -/
set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix
variable {e : ℝ}

/-- The positive ground vectors have strictly positive overlap on each half. -/
theorem signed_step {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {D T J : Matrix ι ι ℝ} (h : Site e D T J) (he : 0 < e)
    {u : ι → ℝ} {v : ι ⊕ ι → ℝ} {s r : ℝ}
    (hu : Good D u s) (hv : Good (P e 1 D T) v r) : s < r := by
  have hp := hu.pos h.neg h.conn
  have hq := hv.pos (P_neg h (mul_pos zero_lt_one he).le) (P_conn h (mul_pos zero_lt_one he))
  have pos (f : ι → ι ⊕ ι) : 0 < u ⬝ᵥ (v ∘ f) :=
    Finset.sum_pos (fun i _ => mul_pos (hp i) (hq (f i))) Finset.univ_nonempty
  have top : D *ᵥ (v ∘ Sum.inl) + e • (v ∘ Sum.inr) = r • (v ∘ Sum.inl) := by
    funext i
    simpa [P, fromBlocks_mulVec, smul_mulVec] using congrFun hv.eig (Sum.inl i)
  have eq := congrArg (fun w => u ⬝ᵥ w) top
  rw [dotProduct_add, symm_dot h.dsym, hu.eig, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at eq
  apply lt_of_mul_lt_mul_right _ (pos Sum.inl).le
  linarith only [eq, mul_pos he (pos Sum.inr)]

theorem signed_strictMono (he : 0 < e) {s : ℕ → ℝ}
    (hs : ∀ n, ∃ u, Good (D e n) u (s n)) : StrictMono s := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨u, hu⟩ := hs n
  obtain ⟨v, hv⟩ := hs (n+1)
  exact signed_step (site he n) he hu hv

end Theory.KitaevCut

