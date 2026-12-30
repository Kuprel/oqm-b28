import ReturnCompact

/-!
# Adjacent intervals with a common rational endpoint
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment

def Covers (n m : ℕ) (r : ℝ) : Prop :=
  (∀ x ∈ Icc 0 r, evaluate x (witness n) < 0) ∧
  (∀ y ∈ Ici r, 0 < evaluate y (witness m))

def Certificate : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (m : ℕ) (r : ℚ), n < m ∧ 0 < (r:ℝ) ∧ Covers n m r

theorem before
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (hn : 0 < n) :
    ∃ r : ℚ, lastLimit < (r:ℝ) ∧ (r:ℝ) < 1 ∧ ∀ x ∈ Icc 0 (r:ℝ),
      evaluate x (witness n) < 0 := by
  suffices ∃ y ∈ Ioc lastLimit 1, ∀ z ∈ failure n, y ≤ z by
    obtain ⟨y,hy,hm⟩ := this
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hy.1
    have hu := hr'.trans_le hy.2
    refine ⟨r,hr,hu,fun x hx => ?_⟩
    exact not_le.mp fun hc => hr'.not_ge ((hm x ⟨⟨hx.1,hx.2.trans hu.le⟩,hc⟩).trans hx.2)
  by_cases hf : (failure n).Nonempty
  · obtain ⟨z,hz,hmin⟩ := (compact_failure n).exists_isLeast hf
    refine ⟨z,⟨?_,hz.1.2⟩,fun _ h₁ => hmin h₁⟩
    have hz₀ : 0 < z := lt_of_le_of_ne hz.1.1 fun he => by
      subst z
      exact (negative_zero hn).not_ge hz.2
    apply not_le.mp
    intro hz'
    have h₀ := (limit_zero_iff hz₀).mp (limit_interior hp h hz₀ hz')
    exact ((zero_iff_negative hz₀).mp h₀ n hn).not_ge hz.2
  exact ⟨1,⟨last_lt_one,le_rfl⟩,fun z hz => False.elim (hf ⟨z,hz⟩)⟩

theorem single_iff_certificate
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Certificate := by
  constructor
  · intro h n hn
    obtain ⟨r,hr,hr',hl⟩ := before hp h hn
    have ht := (rootLimit_mem.1.trans rootLimit_le_lastLimit).trans_lt hr
    obtain ⟨N,hN⟩ := uniform_tail hr
    exact ⟨N+n+1,r,by omega,ht,hl,hN _ (by omega)⟩
  · intro h
    by_contra fail
    obtain ⟨x,y,hx,hxy,hy,k,hk⟩ := sign_reversal hp fail
    obtain ⟨m,r,hm,_,hl,hu⟩ := h (k+1) (by omega)
    have hr : (r:ℝ) < x := not_le.mp fun hle =>
      (hl x ⟨hx.le,hle⟩).not_ge (hk (k+1) (by omega)).1.le
    exact (hk m (by omega)).2.not_ge (hu y (hr.trans hxy).le).le

theorem cover_of_splits (hn : 0 < n) (hr : 0 < r) (h₁ : Split (witness n))
    (h₂ : Split (witness m)) (hl : evaluate r (witness n) < 0)
    (hu : 0 < evaluate r (witness m)) : Covers n m r := by
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with rfl|h
    · exact negative_zero hn
    · exact not_le.mp fun h' => hl.not_ge (split_order h₁ h hx.2 h')
  · exact fun _ hy => split_strict h₂ hr hy hu

end
end Theory.KitaevCut.Return
