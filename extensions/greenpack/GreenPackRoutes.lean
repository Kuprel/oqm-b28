import GreenPackLimits

/-!
# Checking the class assigned to every odd word
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

theorem each_ok {f : ℕ → Bool} (h : ∀ i < n, f i = true) : each f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [each,Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun i hi => h i (by omega))⟩

theorem allFin_ok {p : Fin n → Bool} (h : ∀ i, p i = true) : allFin p = true := by
  refine each_ok fun i hi => ?_
  exact (dite_eq_left hi).trans (h ⟨i,hi⟩)

theorem allBits_ok {p : Bits n → Bool} (h : ∀ x, p x = true) : allBits n p = true := by
  induction n with
  | zero => exact h _
  | succ k ih =>
    rw [allBits]
    exact ih (fun x => Bool.and_eq_true_iff.mpr ⟨h _,h _⟩)

variable (L : ℕ → Fin k) (R : Fin k → ℕ)

def X (n : ℕ) : Sq k := fun a => zEntry (classOf L) (digitsOf (n+3) (R a))
def Y (n : ℕ) : Sq k := fun a => vEntry (classOf L) (digitsOf (n+3) (R a))

def routes (n s : ℕ) : Bool :=
  decide (2 * cap n < (2:ℤ)^s) &&
  allFin (fun a => decide (R a < 2^(n+3)) && (sign (n+3) (digitsOf (n+3) (R a)) == -1) &&
    (L (R a) == a)) &&
  each (fun w => if sign (n+3) (digitsOf (n+3) w) = -1 then
    (zRun L n w (units s) == zRun L n (R (L w)) (units s)) &&
    (vRun L n w (units s) == vRun L n (R (L w)) (units s)) else true) (2^(n+3))

theorem routes_sound (h : routes L R n s = true) :
    Rows (labels (classOf (n := n) L)) (matrix (X L R n)) (matrix (Y L R n)) ∧
      ∀ a, R a < 2^(n+3) := by
  simp only [routes,Bool.and_eq_true,decide_eq_true_eq] at h
  have hr (a : Fin k) := allFin_true h.1.2 a
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
  have hu (a : Fin k) := (hr a).1.1
  refine ⟨rows_sound (R := fun a => digitsOf (n+3) (R a)) ?_,hu⟩
  rw [rowsOK,Bool.and_eq_true]
  constructor
  · refine allFin_ok fun a => ?_
    simp only [classOf,enc_digits (hu a),Bool.and_eq_true,beq_iff_eq]
    exact ⟨(hr a).1.2,(hr a).2⟩
  · apply allBits_ok
    intro x
    split
    · rename_i hx
      have he := each_true h.2 _ (enc_lt x)
      rw [decode,ite_eq_left hx,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,z_pack L (enc_lt x),
        z_pack L (hu _),v_pack L (enc_lt x),v_pack L (hu _),decode] at he
      have z := lim_eq h.1.1 (z_lim _ _) (z_lim _ _) he.1
      have v := lim_eq h.1.1 (v_lim _ _) (v_lim _ _) he.2
      apply allFin_ok
      intro i
      rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
      exact ⟨congrFun z.symm i,congrFun v.symm i⟩
    · rfl

end
end Theory.KitaevPauli.Ring.GreenPack
