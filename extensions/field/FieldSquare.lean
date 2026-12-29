import Kitaev.Cut.Noise

/-! Boundary completions using a matrix whose transpose appears after a boundary flip. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset SoftLeft
noncomputable section

namespace Field
variable {n c : ℕ} {g : ℝ} {K U : Op}

def Adj (n : ℕ) (A D : Op) := ∀ φ ψ : ℕ → ℝ,
    ∑ x ∈ range (2^n), A φ x * ψ x = ∑ x ∈ range (2^n), φ x * D ψ x

theorem square_left (lK : ∀ i ≤ c, Commute K (Lo i))
    (lU : ∀ i ≤ c, Commute U (Lo i)) (jU : ∀ i < c, Commute U (Jo i))
    (f : Jo c * K = U * Jo c) :
    (B (sc g) Lo Jo (c+1) + U * S Lo (c+1)) * (B (sc g) Lo Jo (c+1) + K * S Lo (c+1)) =
      1 + ∑ k ∈ range (c+1), h (sc g) Lo Jo k + U * K - (K+U) * Lo c := by
  let T := S Lo c
  let Z := S Lo (c+1)
  let A := B (sc g) Lo Jo (c+1)
  have r := rel g (c+1)
  have hK : Commute K Z := comm_S _ (fun i hi => lK i (by omega))
  have hT : Commute U T := comm_S _ (fun i hi => lU i (by omega))
  have hB : Commute U (B (sc g) Lo Jo c) :=
    comm_B (r.gc _).symm _ (fun i hi => lU i (by omega)) jU
  have hA : A = (B (sc g) Lo Jo c + sc g * T) * Jo c - T := by
    dsimp [A,T]
    rw [B]
    have k : Commute (Jo c) (S Lo c) := comm_S _ (fun i hi =>
      (r.far c (by omega) i (by omega) (by omega) (by omega)).symm)
    rw [sub_mul, ← add_sub_assoc, sub_mul, mul_assoc (Jo c), ← k.eq, ← mul_assoc (Jo c),
      r.JJ _ (by omega), one_mul]
  have ak : A * K = U * A + (U - K) * T := by
    have t : Commute U (B (sc g) Lo Jo c + sc g * T) :=
      hB.add_right ((r.gc _).symm.mul_right hT)
    have u : Commute K T := comm_S _ (fun i hi => lK i (by omega))
    rw [hA, sub_mul, mul_assoc, f, ← mul_assoc, ← t.eq, ← u.eq]
    simp only [mul_sub, sub_mul, add_mul, mul_add, mul_assoc]
    abel
  have sq : Z * Z = 1 := S_sq r _ le_rfl
  have tz : T * Z = Lo c := (Sm_S r (c+1) le_rfl).1
  have cross : A*Z + Z*A = -(2 * Lo c) := (SoftLeft.main r _ le_rfl).2
  have plus : A * (K * Z) + U * Z * A = -((K+U) * Lo c) := by
    rw [← mul_assoc A, ak, add_mul, mul_assoc U A, mul_assoc U Z, mul_assoc (U-K),
      tz, add_right_comm, ← mul_add, cross]
    rw [show -(2 * Lo c) = (0:Op) - (Lo c + Lo c) by rw [two_mul, zero_sub], mul_sub, mul_zero, mul_add, sub_mul, add_mul]
    abel
  change (A + U*Z)*(A + K*Z) = _
  have endterm : U*Z*(K*Z) = U*K := by
    rw [mul_assoc, ← mul_assoc Z, ← hK.eq, mul_assoc K, sq, mul_one]
  have aa : A*A = 1 + ∑ k ∈ range (c+1), h (sc g) Lo Jo k := (SoftLeft.main r _ le_rfl).1
  rw [add_mul, mul_add, mul_add, endterm, aa]
  rw [← add_assoc, add_assoc _ (A*(K*Z)), plus]
  abel

end Field
end
end Theory.KitaevCut.Window
