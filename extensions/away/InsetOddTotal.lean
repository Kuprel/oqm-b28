import InsetOddAssemble

/-!
# Telescoping over the tree

The state potential is absolutely summable. Its interior terms cancel,
leaving only the root, where the separate boundary inequality applies.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Matrix Galerkin Transfer
noncomputable section

theorem children {g : Series} (hg : Summable g) :
    ∑' w, g w = g [] + ((∑' w, g (false::w)) + ∑' w, g (true::w)) := by
  have hf := prepend.summable_iff.mpr hg
  have ha := hf.comp_injective Sum.inl_injective
  have hb := hf.comp_injective Sum.inr_injective
  have hc := (Summable.tsum_sum ha hb).trans (congrArg₂ (· + ·)
    (tsum_fintype _) hb.tsum_prod)
  rw [Fintype.sum_unique,tsum_bool] at hc
  exact (prepend.tsum_eq g).symm.trans hc

theorem branch {g : Series} (hg : Summable g) (c : Bool) :
    Summable (fun w => g (c::w)) :=
  hg.comp_injective (i := fun w => c::w) (fun _ _ e => (List.cons.inj e).2)

theorem cross {p q : Series} (hp : Fast p) (hq : Fast q) :
    Summable (fun w => p w * q w) := by
  simpa only [coord_one] using pair_summable hp.finite hq.finite

theorem square {p : Series} (hp : Fast p) : Summable (fun w => p w ^ 2) := by
  simpa only [pow_two] using cross hp hp

theorem cancellation {v z b : Series} (hv : Fast v) (hz : Fast z) (hb : Summable b)
    (h0 : 0 ≤ b []) (h : ∀ w, b w + v w ^ 2 / 16 ≤
      (b (false::w) + z (false::w)^2) + (b (true::w) + z (true::w)^2)) :
    pair 1 v v / 16 ≤ pair 1 z z - z [] ^ 2 := by
  let G : Series := fun w => b w + z w ^ 2
  have hg : Summable G := hb.add (square hz)
  have hi := Summable.tsum_le_tsum h (hb.add ((square hv).div_const 16))
    ((branch hg false).add (branch hg true))
  change (∑' w, (b w + v w ^ 2 / 16)) ≤ ∑' w, (G (false::w) + G (true::w)) at hi
  rw [hb.tsum_add ((square hv).div_const 16),tsum_div_const,
    (branch hg false).tsum_add (branch hg true)] at hi
  have hc := children hg
  rw [show (∑' w, G w) = (∑' w, b w) + (∑' w, z w ^ 2) from hb.tsum_add (square hz)] at hc
  change _ = (b [] + z [] ^ 2) + _ at hc
  simp only [pair,coord_one,← pow_two]
  linarith only [hi,hc,h0]

variable {I : Type} [Fintype I] [DecidableEq I] {a : Basis I} {Y : Matrix I I ℝ}
  {P : Matrix (State I) (State I) ℝ} {n : ℕ} {v : Series}

theorem potential (P : Matrix (State I) (State I) ℝ) (Y : Matrix I I ℝ)
    (h : a.Stable) (hv : Stops n v) :
    Summable (fun w => form P (sample a Y v w)) := by
  have hf (i : State I) : Fast (fun w => sample a Y v w i) := by
    rcases i with i|i
    · exact (hv.peeling _ _).fast
    · exact send_fast Y h hv _
  simp only [form,mulVec,dotProduct,Finset.mul_sum]
  apply summable_sum
  intro i _
  apply summable_sum
  intro j _
  simpa only [mul_left_comm (P i j)] using (cross (hf i) (hf j)).mul_left (P i j)

theorem Controls.estimate (g : Controls a Y P) (ha : a.Valid) (hs : a.Stable)
    (hv : Stops n v) (h0 : v [] = 0) :
    pair 1 v v / 16 ≤ pair 1 (result a Y v) (result a Y v) - result a Y v [] ^ 2 := by
  refine cancellation hv.fast (result_fast Y hs hv) (potential P Y hs hv) (g.base ha hv h0) ?_
  intro w
  simpa only [value,observed] using g.local_bound hv w

end
end Theory.KitaevCut.Inset.Machine.Odd
