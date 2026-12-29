import DualRead
import DualPay
import FieldRaw

/-! Integer test at the second active level of the run estimate. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Cert.RawN
open Finset Block Window Window.Dual
variable (r : RawN) (Z : Code)

def entries (α β : ℕ) : ℤ :=
  if α%2 = β%2 then
    if key α < 2^3 then
      if key β < 2^3 then integral r.D r.u (key α) (key β) else 0
    else 0
  else 0

def Encodes : Prop := ∀ α < 84, ∀ β < 84, iM 40 39 Z α β = r.entries α β

def late (k : ℕ) : List Tm := cond (Nat.beq k 9) [th (p2 52) 84 40 39 Z] []

def dualLev (k : ℕ) : List Tm := r.lev k ++ late Z k

variable {r Z}

theorem late_sem (hd : 0 < (r.D:ℝ)) (B : r.Encodes Z) {α β : ℕ}
    (hα : α < 84) (hβ : β < 84) (k : ℕ) :
    (semT 256 α β (late Z k) : ℝ) =
      2^32*(r.D:ℝ)*2^44 * (if k+1 = 10 then tagged (reward r.ε fixed) α β else 0) := by
  by_cases c : k = 9
  · subst k
    rw [late, show Nat.beq 9 9 = true from rfl, Bool.cond_true, ite_eq_left (by decide)]
    simp only [semT, add_zero]
    rw [id_sem (w := 256) 40 39 0 Z hα hβ, Cert.mk, p2_eq, B α hα β hβ, entries, tagged, mask]
    split_ifs <;> push_cast
    · rw [integral_cast hd, ε]
      ring
    all_goals ring
  · have : Nat.beq k 9 = false := by
      cases q : Nat.beq k 9
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true q) c
    rw [late, this, Bool.cond_false, ite_eq_right (by omega)]
    simp [semT]

end Theory.KitaevCut.Cert.RawN
