import KinkMatrixBasic

/-!
# Decode a signed integer matrix with a fixed width per entry
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}

noncomputable def address : ∀ n, Cube n → ℕ
  | 0, _ => 0
  | n+1, x => Sum.elim (fun i => 2 * address n i) (fun i => 2 * address n i + 1) x

def read (m r : ℕ) (A : Cube n → ℕ) : ZM n m :=
  fun x y => (((A x >>> (r * address m y)) % 2^r : ℕ) : ℤ) - 2^(r-1)

def pairRows {α : Type} (x y : Cube n → α) : Cube (n+1) → α := Sum.elim x y
def entry (a : ℕ) : Cube 0 → ℕ := fun _ => a


end
end Theory.KitaevCut.KinkMatrix
