import FallSign

/-!
# A bounded error for the squared one-pin charge

The anticommutator at the first site gives a bound independent of length.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Boundary
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

open KitaevPauli KitaevBlock UnsolvedTargets.Kitaev

def total (t : ℝ) (n : ℕ) : ℝ := (t * signal t n)^2

theorem total_eq (ht : 0 < t) {u : Cube n → ℝ} (hu : Good (arm t n) u s) :
    total t n = s^2 := by rw [total,← signed_signal ht hu]

theorem add_pin {J : Mat n} (hs : Site t (arm t n) (T n) J) (v : Cube n → ℝ) :
    q (A t n) v = q (arm t n) v + (2*t+1) * (v ⬝ᵥ v) - 2*(v ⬝ᵥ (J *ᵥ v)) := by
  have h := congrArg (fun M => v ⬝ᵥ (M *ᵥ v)) hs.anti
  simp only [add_mulVec,← mulVec_mulVec,dotProduct_add,smul_mulVec,sub_mulVec,
    one_mulVec,dotProduct_smul,dotProduct_sub,smul_eq_mul] at h
  rw [symm_dot hs.dsym,symm_dot hs.tsym v (arm t n *ᵥ v)] at h
  rw [show A t n = arm t n + T n by unfold A arm; abel,q,q,add_mulVec]
  simp only [add_dotProduct,dotProduct_add,unit_image hs.tsym hs.tsq]
  linarith only [h]

theorem cut_compare (ht : 0 < t) (hr : 1-α = α*(1+t)) (n : ℕ) :
    (α^2/2)*(total t n + 2*t - 1) ≤ cutE α (n+1) ∧
      cutE α (n+1) ≤ (α^2/2)*(total t n + 2*t + 1) := by
  obtain ⟨J,hJ⟩ := has_site ht n
  obtain ⟨u,s,hu⟩ := exists_arm ht n
  rw [total_eq ht hu]
  constructor
  · obtain ⟨v,hv,hq⟩ := cut_attained ht hr n
    have hp := (dot_self_nonneg v).lt_of_ne fun h => hv (dot_self_eq_zero' h.symm)
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [← hq,mul_assoc,add_pin hJ]
    exact mul_le_mul_of_nonneg_left (by linarith only [hu.least v,hJ.jle v]) (by positivity)
  · apply le_trans (Splice.cut_trial hr hu.unit)
    have nn : 0 ≤ u ⬝ᵥ (J *ᵥ u) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hu.nonneg i)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hJ.jpos i j) (hu.nonneg j))
    have val : q (arm t n) u = s^2 := by
      rw [q,hu.eig,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,hu.unit]
      ring
    rw [add_pin hJ,val,hu.unit]
    exact mul_le_mul_of_nonneg_left (by linarith only [nn]) (by positivity)


theorem scale_limit (ht : 0 < t) (hr : 1-α = α*(1+t)) :
    α^2/2 * limit t = densityE α := by
  have he : 1/(2+t) = α :=
    (div_eq_iff (by positivity : 2+t ≠ 0)).mpr (by linarith)
  have hm : α ∈ Icc (0:ℝ) (1/2) := by
    rw [← he]
    exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  have h := density_nonneg hm
  have ha : 0 < α := he ▸ (by positivity : 0 < 1/(2+t))
  rw [limit,bulk,he,show t/(2+t) = t*α by rw [← he]; ring,
    mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem bounded_error (ht : 0 < t) (n : ℕ) :
    ((n:ℝ)+1)*limit t - 2*(1+t) ≤ total t n ∧
    total t n ≤ ((n:ℝ)+1)*limit t + 2*√2*(2+t)-2*t := by
  let a := 1/(2+t)
  have ha : a ∈ Icc (0:ℝ) (1/2) :=
    ⟨by unfold a; positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  have hr : 1-a = a*(1+t) := by unfold a;field_simp;ring
  have hp : 0 < a^2/2 := by unfold a; positivity
  have eq : a*(2+t) = 1 := by unfold a;field_simp
  obtain ⟨hl,hu⟩ := cut_compare ht hr n
  have h := cut_bounds ha (n := n+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one,← scale_limit ht hr] at h
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hu,h.2]
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hl,h.1,congrArg (fun x => √2*a*x) eq]

def error (t : ℝ) := 2+2*√2*(2+t)

theorem block_error (ht : 0 < t) (n m : ℕ) :
    |total t (n+m) - total t n - m*limit t| ≤ error t := by
  obtain ⟨a,b⟩ := bounded_error ht n
  obtain ⟨c,d⟩ := bounded_error ht (n+m)
  rw [Nat.cast_add] at c d
  unfold error
  exact abs_le.mpr ⟨by linarith only [b,c],by linarith only [a,d]⟩

end
end Theory.KitaevCut.Boundary
