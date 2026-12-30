import RenewalTilePair

/-!
# Moving the charge to the output of a two-ended term

Each side of the adjoint identity can be evaluated at a fixed depth.
No bound on the charge of a general series is used here.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {n : ℕ} {u v : Series}

theorem along_swap (n : ℕ) (u v : Series) : along n u v = along n v u := by
  rw [along_eq,along_eq,_root_.mul_comm]

theorem along_next (n : ℕ) (u v : Series) :
    along (n+1) u v = u [] * v [] + along n (tailAt false u) (tailAt false v) +
      along n (tailAt true u) (tailAt true v) := rfl

theorem along_toggle (n : ℕ) (u v : Series) :
    along n (toggle u) v = along n u (toggle v) := by
  cases n
  · rfl
  · rw [along_next,along_next]
    simp only [tailAt_toggle0,tailAt_toggle1,toggle_nil]
    ring

theorem sub_along (n : ℕ) (u v f : Series) :
    along n (u-v) f = along n u f - along n v f := by
  simp only [along_eq,_root_.sub_mul,nodes_sub]

theorem along_charge (e : ℝ) (n : ℕ) (u v : Series) :
    along n (charge e u) v = along n u (charge e v) := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [along_next,along_next,tailAt_charge0,tailAt_charge1,tailAt_charge0,tailAt_charge1]
    simp only [charge_nil,add_along,smul_along,sub_along,map_add,map_sub,map_smul,
      smul_eq_mul,ih,along_toggle]
    ring

theorem along_plus (e : ℝ) (n : ℕ) (u v : Series) :
    along n (plus e u) v = along n u (plus e v) := by
  rw [plus,plus,add_along,along_charge,smul_along,along_toggle,map_add,map_smul,smul_eq_mul]

theorem Stops.toggle (hu : Stops n u) : Stops n (Renewal.toggle u) := by
  rintro (_|⟨i,w⟩) hw
  · rfl
  · exact hu ((!i) :: w) hw

theorem Stops.charge (hu : Stops n u) (e : ℝ) : Stops n (Renewal.charge e u) := by
  intro w
  induction w generalizing u n with
  | nil => intro; rfl
  | cons i w ih =>
    intro hw
    have hu' : Stops (n-1+1) u := hu.increase (by omega)
    have hw' : n-1 ≤ w.length := by simp at hw; omega
    have h0 (l : Bool) : u (l :: w) = 0 := hu _ hw
    have h (k : Bool) : Stops (n-1) (tailAt k u) := hu'.bit false k
    cases i <;> simp only [Renewal.charge,h0,ih (h false) hw',ih (h true) hw',
      (h true).toggle _ hw'] <;> ring

theorem Stops.plus (hu : Stops n u) (e : ℝ) : Stops n (Renewal.plus e u) := by
  intro w hw
  simp [Renewal.plus,hu.charge e w hw,hu.toggle w hw]

theorem pair_plus (hv : Stops n v) (e : ℝ) (u : Series) :
    pair 1 u (plus e v) = pair 1 (plus e u) v := by
  rw [pair_comm,along_one (hv.plus e),along_plus,pair_comm (plus _ _),along_one hv]

end
end Theory.KitaevCut.Renewal.Ends
