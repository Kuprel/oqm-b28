import Nine047
import Kitaev.Cut.Criterion

/-!
# Finite signs and coercivity at the sharper coupling

These results use the nine-site certificate alone. No series or
infinite-volume hypotheses enter the chain-length bounds.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Count.Lift.WindowSites
open Matrix
noncomputable section

variable {a b k l t : ℝ} {n : ℕ}

theorem coupling : (1:ℝ)/(2+12943/100000) = 100000/212943 ∧
    (100000:ℝ)/212943 < 0.47 := by norm_num

theorem root2299 (hn : n+1 ≤ 2299) : 0.12943235 < firstRoot n :=
  nine_first (k := 2298) (by decide) (by decide) (by omega) (by norm_num)

theorem root503 (hn : n+1 ≤ 503) : 0.14174816 < firstRoot n :=
  nine_first (k := 502) (by decide) (by decide) (by omega) (by norm_num)

theorem signs (hn : n+1 ≤ 2299) (hb : 0 < b) (hi : b ≤ 0.12943235) :
    NegativeAt b n ∧ (D b n).det ≠ 0 := by
  have ht := hi.trans_lt (root2299 hn)
  exact ⟨negative_before_first hb ht,fun eq => ht.not_ge ((firstRoot_least n).2 ⟨hb,eq⟩)⟩

theorem endpoint (hn : n+1 ≤ 2299) :
    NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  signs hn (by norm_num) (by norm_num)

theorem compare (ha : 0 < a) (hb : 0 < b) (t : ℝ) (v : Cube n → ℝ) :
    t * q (D a n) v ≤ (t+t^2)*q (D b n) v +
      (t+1)*(((n:ℝ)+1)*(a-b)^2*(v ⬝ᵥ v)) := by
  rw [← charge_difference ha hb n v]
  have hn := dot_self_nonneg ((t+1) • (D b n *ᵥ v) - (D a n *ᵥ v))
  simp only [q,sub_mulVec,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul] at hn ⊢
  linarith only [hn]

theorem uniform {m : ℕ} (lo : 6 ≤ n) (hi : n+1 ≤ m)
    (hb : 0.126 ≤ b) (he : b ≤ 0.12943) (ht : 0 < t)
    (cost : (t+t^2)*k + (t+1)*m*(0.00343:ℝ)^2 ≤
      t*((2669042268556:ℝ)/17592186044416 -
        956616302/17592186044416 * ((m:ℝ)-7))) (v : Cube n → ℝ) :
    k * (v ⬝ᵥ v) ≤ q (D b n) v := by
  have nn : (n:ℝ)+1 ≤ m := by exact_mod_cast hi
  have dist : (63/500-b)^2 ≤ (0.00343:ℝ)^2 := by
    rw [sub_sq_comm]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have base := mul_le_mul_of_nonneg_left (nine126 n lo v) ht.le
  have small := compare (by norm_num : (0:ℝ) < 63/500) (by linarith : 0 < b) t v
  have d := mul_le_mul nn dist (sq_nonneg _) (by positivity)
  have z := dot_self_nonneg v
  have h₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d
    (show 0 ≤ t+1 by positivity)) z
  have h₁ := mul_le_mul_of_nonneg_right cost z
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nn ht.le) z
  apply le_of_mul_le_mul_left _ (show 0 < t+t^2 by positivity)
  linarith only [base,small,h₀,h₁,h₂]

theorem lower503 (hn : 6 ≤ n) (hi : n+1 ≤ 503)
    (hb : 0.126 ≤ b) (he : b ≤ 0.12943) (v : Cube n → ℝ) :
    0.07632377 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  uniform (t := 0.27845) hn hi hb he (by norm_num) (by norm_num) v

theorem lower2299 (hn : 6 ≤ n) (hi : n+1 ≤ 2299)
    (hb : 0.126 ≤ b) (he : b ≤ 0.12943) (v : Cube n → ℝ) :
    1.27248e-8 * (v ⬝ᵥ v) ≤ q (D b n) v :=
  uniform (t := 1458) hn hi hb he (by norm_num) (by norm_num) v

theorem sites_503 : NegativeAt (12943/100000) 502 ∧
    (D (12943/100000) 502).det ≠ 0 ∧
    ∀ v : Cube 502 → ℝ, 0.07632377 * (v ⬝ᵥ v) ≤ q (D (12943/100000) 502) v :=
  ⟨(endpoint (by decide : 502+1 ≤ 2299)).1,(endpoint (by decide : 502+1 ≤ 2299)).2,
    lower503 (by decide) (by decide) (by norm_num) (by norm_num)⟩

end
end Theory.KitaevCut.Count.Lift.WindowSites
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.coupling
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.root2299
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.root503
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.signs
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.endpoint
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.compare
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.uniform
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.lower503
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.lower2299
#audit_theorem Theory.KitaevCut.Count.Lift.WindowSites.sites_503
