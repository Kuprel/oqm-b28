import DuoBalance

/-!
# A polynomial in two independent variables for the two directions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial

abbrev Two := (ℕ[X])[X]

def atOne (y : ℝ) : ℕ[X] →+* ℝ := eval₂RingHom (Nat.castRingHom ℝ) y
def plug (x y : ℝ) : Two →+* ℝ := eval₂RingHom (atOne y) x

theorem plug_X (x y : ℝ) : plug x y X = x := eval₂_X _ _
theorem plug_CX (x y : ℝ) : plug x y (C X) = y := by
  change eval₂ (atOne y) x (C X) = y
  rw [eval₂_C]
  exact eval₂_X _ _

theorem atOne_eval (y : ℝ) (f : ℕ[X]) : atOne y f = value y f :=
  eval₂_eq_eval_map _

theorem plug_eval (x y : ℝ) (f : Two) :
    plug x y f = eval x (f.map (atOne y)) := eval₂_eq_eval_map _

theorem plug_ext {f g : Two} (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → plug x y f = plug x y g) :
    f = g := by
  have hm (y : ℝ) (hy : 0 ≤ y) : f.map (atOne y) = g.map (atOne y) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ici_infinite (0:ℝ)).mono
    intro x hx
    simpa only [mem_ofPred_eq,plug_eval] using h x y hx hy
  ext i j
  have he : (f.coeff i).map (Nat.castRingHom ℝ) = (g.coeff i).map (Nat.castRingHom ℝ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ici_infinite (0:ℝ)).mono
    intro y hy
    have hc := congrArg (fun F : ℝ[X] => F.coeff i) (hm y hy)
    simpa only [mem_ofPred_eq,coeff_map,atOne_eval,value] using hc
  exact Nat.cast_injective (R := ℝ) (by
    simpa only [coeff_map,Nat.coe_castRingHom] using congrArg (fun F : ℝ[X] => F.coeff j) he)

def paint (X₁ X₂ : Two) (i j : Fin 2) (w v : Two) :=
  (if i = 0 then v else (1+X₁+X₂)*w) + (if j = 0 then X₁ else X₂)*v

noncomputable def build (X₁ X₂ : Two) (g : Config n → ℕ) : ℕ → Config n → Two
  | 0, u => (g u : Two)
  | k+1, u => ∑ i : Fin (n+3),
      paint X₁ X₂ (u.1 i) (u.1 (i+1)) (build X₁ X₂ g k u) (build X₁ X₂ g k (turn i u))

def color (n k : ℕ) := ∑ u : Config n, build X (C X) (fun _ => 1) k u

def ends (n k : ℕ) := ∑ i, build (C X) X (targets n) k (point i)

end
end Theory.KitaevPauli.Ring.Duo
