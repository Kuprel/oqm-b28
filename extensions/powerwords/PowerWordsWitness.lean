import PowerWordsSeeds

/-! Two independent word lengths and starting vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PowerWords
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

theorem sign (ht : 0 < t) (hu : Good (D t n) u 0) (hi : expectation u i < 0)
    (l r : Bool) :
    ∀ᶠ p : ℕ × ℕ in atTop, ((step t n)^p.1 *ᵥ seed n l) ⬝ᵥ
      (skip n i *ᵥ ((step t n)^p.2 *ᵥ seed n r)) < 0 := by
  obtain ⟨c,hc,f⟩ := converge ht hu l
  obtain ⟨d,hd,g⟩ := converge ht hu r
  have lt : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop (m,m)).mono fun _ e => e.1
  have rt : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop (m,m)).mono fun _ e => e.2
  have cc : Continuous fun a : V n × V n => a.1 ⬝ᵥ (skip n i *ᵥ a.2) := by
    unfold dotProduct Matrix.mulVec dotProduct; fun_prop
  have hl := cc.continuousAt.tendsto.comp ((f.comp lt).prodMk_nhds (g.comp rt))
  have neg : (c • u) ⬝ᵥ (skip n i *ᵥ (d • u)) < 0 := by
    rw [smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hd hi)
  refine (hl.eventually (gt_mem_nhds neg)).mono ?_
  rintro ⟨j,k⟩ h
  change run t n l j ⬝ᵥ (skip n i *ᵥ run t n r k) < 0 at h
  rw [run,run,smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  have := shift_pos t n
  exact lt_of_not_ge fun e => h.not_ge (mul_nonneg (by positivity) (mul_nonneg (by positivity) e))

def losses (A B : Mat n) (i : ℕ) : Prop :=
  ∀ l r : Bool, ∀ᶠ p : ℕ × ℕ in atTop, badPair A B (seed n l) (seed n r) i p.1 p.2

theorem witness {A B : Mat n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (mix : step t n = a • A + b • B) (ht : 0 < t)
    (hu : Good (D t n) u 0) (hi : expectation u i < 0) :
    losses A B i := by
  intro l r
  have h := sign ht hu hi l r
  rw [mix] at h
  exact h.mono fun _ h => choose ha hb _ _ _ _ _ h

theorem plain (ht : 0 < t) (hu : Good (D t n) u 0) (hi : expectation u i < 0) :
    losses (idle n) (move n) i :=
  witness zero_le_one (show 0 ≤ 2*t by positivity) (by rw [one_smul,split ht]) ht hu hi

end
end Theory.KitaevCut.PowerWords
