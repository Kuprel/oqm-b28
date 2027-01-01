import ReflectCutHalf

/-!
# Strict inequalities after any initial string of empty sites
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.ReflectCut
open Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

structure Pair (x : V n) : Prop where
  pos : ∀ i, 0 < x i
  dual : ∀ i, 0 < walsh n x i

theorem pair {u : V n} (ht : 0 < t) (hu : Good (D t n) u s) : Pair u := by
  have h := hu.pos (site ht n).neg (site ht n).conn
  exact ⟨h, by rw [fixed ht hu]; exact h⟩

variable {x : V (n+1)}

theorem Pair.left (h : Pair x) : Pair (lo x) :=
  ⟨fun _ => h.pos _,fun i => lt_of_le_of_lt (abs_nonneg _) (strict h.dual i)⟩

theorem Pair.ordered (h : Pair x) : (∑ i, hi x i) < ∑ i, lo x i := by
  have b := strict h.dual (vac n)
  rw [vacuum,vacuum] at b
  exact (mul_lt_mul_iff_right₀ (pow_pos f_pos n)).mp ((le_abs_self _).trans_lt b)

theorem Pair.squares (h : Pair x) : hi x ⬝ᵥ hi x < lo x ⬝ᵥ lo x := by
  rw [← iso (hi x), ← iso (lo x)]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  have hi' := strict h.dual i
  change walsh n (hi x) i * walsh n (hi x) i < walsh n (lo x) i * walsh n (lo x) i
  obtain ⟨a,b⟩ := abs_lt.mp hi'
  nlinarith [mul_pos (sub_pos.mpr b) (sub_pos.mpr a)]

noncomputable def emptyStart : (k : ℕ) → V (n+k) → V n
  | 0, u => u
  | k+1, u => emptyStart k (lo u)

theorem inherit_pair (k : ℕ) (u : V (n+k)) (h : Pair u) : Pair (emptyStart (n := n) k u) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (lo u) h.left

theorem after_zeros (k : ℕ) {u : V (n+1+k)} (ht : 0 < t)
    (hu : Good (D t (n+1+k)) u s) :
    let v := emptyStart (n := n+1) k u
    (∀ i, |walsh n (hi v) i| < walsh n (lo v) i) ∧
    ((∑ i, hi v i) < ∑ i, lo v i) ∧ hi v ⬝ᵥ hi v < lo v ⬝ᵥ lo v := by
  have h := inherit_pair (n := n+1) k u (pair ht hu)
  exact ⟨strict h.dual,h.ordered,h.squares⟩

end
end Theory.KitaevCut.ReflectCut
