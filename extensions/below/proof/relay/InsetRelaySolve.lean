import InsetRelayBound

/-!
# The common Gram matrix and the mixed response images
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Relay
open Ends Ends.Line Matrix Board Minor
noncomputable section
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I] [DecidableEq J]
    {p : Frame I} {q : Frame J} {s : Frame N} {c : Relay} {a : Basis I} {b : Basis J}

theorem Checked.common (g : c.Checked p.n q.n 1)
    (h : c.Source p q a.trans b.trans (1/2^223))
    (hp : p.n ≤ 40) (ha : Strong a) (hb : Strong b)
    (hf : Near (p.times q) Frame.single (slab 1 c.F) scale
      (bundle fun _ => a.initial*b.initialᵀ) (1/2^202)) :
    Near (p.times q) Frame.single (slab 1 c.X) scale (bundle fun _ => gram a b) (1/2^167) := by
  have hv := (g.discrepancy h hf).weaken (budget_low hp h.cols)
  have hd : Fintype.card (I × J) ≤ 8192 := by
    rw [Fintype.card_prod,p.card,q.card]
    exact (Nat.mul_le_mul hp h.cols).trans (by decide)
  have hh := (ha.same hb).product hv
  rw [Matrix.mul_sub,recover_projected (same_resolves ha.stable hb.stable),effect_bundle,
    ← gram_eq ha.stable hb.stable] at hh
  refine ⟨clipped_fit g.x,scale_pos,hh.weaken ?_⟩
  have he : (Fintype.card (I × J):ℝ) ≤ 8192 := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^14*(1/2^194))).trans
    (by norm_num)

theorem Checked.mixed (g : c.Checked p.n q.n s.n)
    (h : c.Source p q (fun d => (a.trans d)ᵀ) b.trans (1/2^218))
    (ha : Strong a) (hb : Strong b) {F : N → Matrix I J ℝ}
    (hf : Near (p.times q) s (slab s.n c.F) scale (bundle F) (1/2^202)) :
    Near (p.times q) s (slab s.n c.X) scale
      (bundle fun t => effect (mixedInverse a b) (F t)) (1/2^160) := by
  have hv := (g.discrepancy h hf).weaken (budget h.rows h.cols)
  have hd : Fintype.card I * Fintype.card J ≤ 16384 := by
    rw [p.card,q.card]
    exact (Nat.mul_le_mul h.rows h.cols).trans (by decide)
  exact ⟨clipped_fit g.x,scale_pos,(mixed_control ha hb hd hv (by positivity)).weaken
    (by norm_num)⟩

def removed (c : Relay) (n : ℕ) := (slab n c.X).sub (slab n c.F)

theorem Checked.strict (g : c.Checked p.n q.n s.n)
    (h : c.Source p q (fun d => (a.trans d)ᵀ) b.trans (1/2^218))
    (ha : Strong a) (hb : Strong b) {F : N → Matrix I J ℝ}
    (hf : Near (p.times q) s (slab s.n c.F) scale (bundle F) (1/2^202)) :
    Near (p.times q) s (c.removed s.n) scale
      (bundle fun t => effect (mixedInverse a b - 1) (F t)) (1/2^159) := by
  rw [drop_identity]
  exact ((g.mixed h ha hb hf).sub hf).widen (by norm_num)

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Relay
