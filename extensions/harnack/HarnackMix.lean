import HarnackMean

/-!
# Combining two changes of rate

One geometric mean combines the two perturbations. Two further
means with the ground vector reduce the cost to a fourth root.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}
variable {q : Cube n → ℝ}

theorem Entries.add (hE : Entries E) (hF : Entries F) : Entries (E+F) :=
  fun i j => add_nonneg (hE i j) (hF i j)

theorem Entries.zero (n : ℕ) : Entries (0 : Mat n) := fun _ _ => le_rfl

theorem minor_add (hE : Minor A E (2*t)) (hF : Minor A F (2*t)) :
    Minor A (E+F) t := by
  intro i j h
  rw [Matrix.add_apply]
  linarith only [hE i j h,hF i j h]

theorem mean_lower (hu : ∀ i, 0 < u i) (hv : u ≤ v) (hf : u ≤ f) :
    u ≤ mean v f := by
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (hv i) (hf i) (hu i).le ((hu i).le.trans (hv i))

theorem mean_upper (hu : ∀ i, 0 < u i) (hv : u ≤ v) (hf : u ≤ f)
    (hc : 0 ≤ c) (he : a*b = c^2)
    (hp : v ≤ a • u) (hq : f ≤ b • u) : mean v f ≤ c • u := by
  intro i
  change √(v i * f i) ≤ c * u i
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hc (hu i).le,?_⟩
  calc
    _ ≤ a*u i * (b*u i) := mul_le_mul (hp i) (hq i) ((hu i).le.trans (hf i))
      ((hu i).le.trans (hv i) |>.trans (hp i))
    _ = _ := by rw [mul_pow,← he];ring

theorem above_ground (hA : A *ᵥ u = 0) : Above A u 0 := by
  intro i
  rw [hA,Pi.zero_apply,zero_mul]

theorem above_half (ht : 0 < t) (hc : 0 < c) (hE : Entries E)
    (hA : Minor A E t) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hg : A *ᵥ u = 0) (hp : Above (A+tilt t c • E) v a) :
    Above (A+c • E) (mean v u) (a/2) := by
  have h := above_mix ht hc hE (Entries.zero n) (by simpa using hA :
    Minor A (E+0) t) hv hu hp (by simpa using above_ground hg :
    Above (A+tilt t c • 0) u 0)
  simpa using h

def power (t : ℝ) := tilt t (tilt t (tilt t 4))

def mix (u v f : Cube n → ℝ) : Cube n → ℝ := mean (mean (mean v f) u) u

theorem mix_above (ht : 0 < t) (hE : Entries E) (hF : Entries F)
    (he : Minor A E (2*t)) (hf : Minor A F (2*t)) (hu : ∀ i, 0 < u i)
    (hv : u ≤ v) (hl : u ≤ f) (hg : A *ᵥ u = 0) (hp : Above (A+power t • E) v a)
    (hq : Above (A+power t • F) f a) :
    Above (A+(4:ℝ) • (E+F)) (mix u v f) (a/4) := by
  have h := minor_add he hf
  have h4 : 0 < (4:ℝ) := by norm_num
  have h5 := tilt_pos ht h4
  have k := tilt_pos ht h5
  have lv : ∀ i, 0 < v i := fun i => (hu i).trans_le (hv i)
  have lf : ∀ i, 0 < f i := fun i => (hu i).trans_le (hl i)
  have p := above_mix ht k hE hF h lv lf hp hq
  have z := mean_pos lv lf
  have b := above_half ht h5 (hE.add hF) h hu z hg p
  have y := above_half ht h4 (hE.add hF) h hu (mean_pos z hu) hg b
  rwa [show (a+a)/2/2/2 = a/4 by ring] at y

theorem mix_bounds (hK : 0 < K) (hu : ∀ i, 0 < u i) (hv : u ≤ v) (hf : u ≤ f)
    (hp : v ≤ (K^4) • u) (hq : f ≤ (K^4) • u) :
    u ≤ mix u v f ∧ mix u v f ≤ K • u := by
  have h := mean_lower hu hv hf
  have g := mean_lower hu h le_rfl
  have e : u ≤ (1:ℝ) • u := by rw [one_smul]
  have w : mean v f ≤ (K^4) • u :=
    mean_upper hu hv hf (by positivity) (by ring) hp hq
  have y : mean (mean v f) u ≤ (K^2) • u :=
    mean_upper hu h le_rfl (by positivity) (by ring) w e
  exact ⟨mean_lower hu g le_rfl,
    mean_upper hu g le_rfl (by positivity) (by ring) y e⟩

end
end Theory.KitaevCut.Harnack
