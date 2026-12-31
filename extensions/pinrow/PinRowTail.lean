import PinRowEigen

/-!
# Extracting the signed eigenvalue from two endpoint counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def singleSum : ∀ {n}, Vec n → ℝ :=
  @Nat.rec (fun n => Vec n → ℝ) (fun _ => 0) (fun n f x => f (kept x) + added x (vac n))

theorem single_step (x : Vec (n+1)) :
    singleSum x = singleSum (kept x) + added x (vac n) := rfl

theorem single_scale (x : Vec n) (t : ℝ) : singleSum (t • x) = t * singleSum x := by
  induction n with
  | zero => change (0:ℝ) = t*0;ring
  | succ n ih =>
    change singleSum (t • kept x) + t * added x (vac n) = _
    rw [ih,single_step x,mul_add]

theorem single_limit : Continuous (fun x : Vec n => singleSum x) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h : Continuous (fun x : Vec (n+1) => kept x) :=
      continuous_pi fun y => continuous_apply (Sum.inl y)
    exact (ih.comp h).add (continuous_apply (Sum.inr (vac n)))

theorem vac_apply (t : ℝ) (x : Vec n) :
    (D t n *ᵥ x) (vac n) = (t-1)*x (vac n) + t*singleSum x := by
  induction n with
  | zero =>
    rw [D,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
    change _ = _ + t*0
    ring
  | succ n ih =>
    have eq := congrFun (fromBlocks_mulVec (D t n) ((1*t) • 1) ((1*t) • 1)
      (-D t n - (2:ℝ) • T n) x) (Sum.inl (vac n))
    refine eq.trans ?_
    simp only [Sum.elim_inl,Pi.add_apply,smul_mulVec,one_mulVec,Pi.smul_apply,
      smul_eq_mul,one_mul]
    change (D t n *ᵥ kept x) (vac n) + t * added x (vac n) =
      (t-1)*kept x (vac n) + t*singleSum x
    rw [ih,single_step x]
    ring

def odds (v : Vec n) := singleSum v / v (vac n)

theorem mode_identity {u : Vec n} (ht : 0 < t) (hu : Good (D t n) u s) :
    s = t*(1+odds u)-1 := by
  have h := vac_apply t u
  rw [hu.eig,Pi.smul_apply,smul_eq_mul] at h
  have h0 := hu.pos (site ht n).neg (site ht n).conn (vac n)
  rw [odds]
  field_simp
  linarith only [h]

theorem odds_scale (v : Vec n) (hc : c ≠ 0) : odds (c • v) = odds v := by
  rw [odds,single_scale,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc,odds]

theorem odds_limit {u : Vec n} (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => odds (steps t n (2*k))) atTop (𝓝 (odds u)) := by
  have hl := limit_steps ht hu
  have he := ((single_limit.tendsto _).comp hl).div
    (tendsto_pi_nhds.mp hl (vac n))
    (show (u (vac n) • u) (vac n) ≠ 0 from
      mul_ne_zero (hu.pos (site ht _).neg (site ht _).conn _).ne'
        (hu.pos (site ht _).neg (site ht _).conn _).ne')
  have hp := radius_nonneg ht hu
  have e (k : ℕ) : (1+radius n t s)⁻¹ ^ (2*k) ≠ 0 := by positivity
  change Tendsto (fun k : ℕ => odds (((1+radius n t s)⁻¹ ^ (2*k)) • steps t n (2*k)))
    atTop (𝓝 (odds (u (vac n) • u))) at he
  simpa only [odds_scale _ (e _),odds_scale _ (hu.pos (site ht _).neg (site ht _).conn _).ne']
    using he

end
end Theory.KitaevCut.PinRow
