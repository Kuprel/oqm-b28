import HarnackAffinity

/-!
# A test at a moving site and at any fixed site
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}
open Filter KitaevLimit

def weight (t : ℝ) (n i : ℕ) := 1 / (((n:ℝ)+2)*ratio t ^ (4*i))

theorem weight_pos (ht : 0 < t) (n i : ℕ) : 0 < weight t n i := by
  have h := ratio_pos ht
  unfold weight
  positivity

theorem affinity_bound (ht : 0 < t) (n i : ℕ) :
    weight t n i * deficit t t n ^ 2 ≤ (t*affinity t n i / ratio t ^ i)^2 := by
  have k := mul_le_mul_of_nonneg_left (affinity_ge ht n i) (weight_pos ht n i).le
  refine k.trans (le_of_eq ?_)
  have l := ratio_pos ht
  have e : ratio t ^ (4*i) = (ratio t ^ i)^4 := by rw [Nat.mul_comm,pow_mul]
  rw [weight,e]
  field_simp

theorem eventual_lower (ht : 0 < t) (hp : 0 < bulk t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      weight t n i * c ≤ (t*affinity t n i / ratio t ^ i)^2 := by
  obtain ⟨x,hx,he⟩ := uniform_gap ht hp
  refine ⟨(x*t)^2,by positivity,?_⟩
  filter_upwards [he] with n hn i
  have h := (lt_div_iff₀ ht).mp (hn t ⟨ht,le_rfl⟩)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hx ht).le h.le 2)
    (weight_pos ht n i).le).trans (affinity_bound ht n i)

theorem at_moving_site (ht : 0 < t) (j : ℕ → ℕ)
    (hw : ¬ Summable (fun n => weight t n (j n))) :
    bulk t = 0 ↔ Summable (fun n => (t*affinity t n (j n) / ratio t ^ j n)^2) := by
  refine ⟨fun h => summable_affinity ht h j,fun h => ?_⟩
  by_contra he
  obtain ⟨c,hc,hp⟩ := eventual_lower ht (lt_of_le_of_ne (Propagation.nonnegative ht) (Ne.symm he))
  apply hw
  apply Summable.of_norm_bounded_eventually (h.mul_right c⁻¹)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hp] with n hn
  rw [Real.norm_of_nonneg (weight_pos ht n _).le,← div_eq_mul_inv]
  exact (le_div_iff₀ hc).mpr (hn _)

theorem constant_weight (ht : 0 < t) (i : ℕ) :
    ¬ Summable (fun n => weight t n i) := by
  intro h
  have k := ratio_pos ht
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).mp
  apply (h.mul_right (ratio t ^ (4*i))).congr
  intro n
  rw [weight,Nat.cast_add,Nat.cast_ofNat]
  field_simp

theorem at_fixed_site (ht : 0 < t) (i : ℕ) :
    bulk t = 0 ↔ Summable (fun n => affinity t n i ^ 2) := by
  rw [at_moving_site ht (fun _ => i) (constant_weight ht i)]
  have k := ratio_pos ht
  constructor
  · intro h
    apply (h.mul_left ((ratio t ^ i/t)^2)).congr
    intro n
    rw [← mul_pow]
    field_simp
  · intro h
    apply (h.mul_left ((t/ratio t ^ i)^2)).congr
    intro n
    rw [← mul_pow]
    ring

end
end Theory.KitaevCut.Harnack
