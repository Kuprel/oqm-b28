import RenewalFront
import RenewalBack

/-!
# Evaluation of the run inequality on a word

For the second operator reverse the words first. In both orientations
the next state is obtained by adding a zero to the left. At the empty
word or a word beginning with one the initial storage is zero.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Storage
open Separator Lengths
noncomputable section

def dataAt (s : ℝ) (f : Series) (w : Word) := s^w.length * f w

def prior (s : ℝ) (f : Series) : Word → ℝ
  | false :: w => dataAt s f w
  | _ => 0

def stored (V : ℕ → Form) (s : ℝ) (f : Series) (w : Word) :=
  (V (initial w)).value (dataAt s (leftRun f) w) (prior s f w)

def applyRun (i : Bool) (e : ℝ) (f : Series) :=
  if i then frontMap e f else reflected (backMap e (reflected f))

variable {s e g : ℝ} {f : Series} {V : ℕ → Form} {i : Bool}

theorem memory (hs : 0 < s) (hf : Decays f) (w : Word) :
    dataAt s (leftRun f) w = dataAt s f w + s⁻¹ * dataAt s (leftRun f) (false::w) := by
  unfold dataAt
  rw [strip_left hf w, List.length_cons, pow_succ]
  field_simp

theorem reflected_proj (f : Series) (w : Word) :
    proj (reflected f) w.reverse = if initial w = 0 then f w else 0 := by
  cases w with
  | nil => simp [proj, initial, reflected]
  | cons i w =>
    have h0 : empty (i :: w).reverse = 0 := by
      cases h : (i :: w).reverse with
      | nil => simp at h
      | cons => rfl
    simp only [proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0]
    cases i <;> simp [endOne, initial, reflected]

theorem reflected_run (f : Series) (w : Word) :
    run back (reflected f) w.reverse = leftRun f w := by
  simp [run, back, leftRun, front, reflected]

theorem back_action (e : ℝ) (f : Series) (w : Word) :
    applyRun false e f w =
    e*leftRun f w + (top false (decide (initial w = 0)) - 0.6)*f w := by
  change (rightRun e (reflected f) - (0.6:ℝ) • reflected f) w.reverse = _
  rw [rightRun, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    reflected_proj, reflected_run]
  by_cases h : initial w = 0 <;> simp [reflected, h, top] <;> ring

theorem front_action (s e : ℝ) (f : Series) (w : Word) :
    dataAt s (applyRun true e f) w =
    e * dataAt s (leftRun f) w - 0.6 * dataAt s f w +
    old true (decide (initial w = 0)) s * prior s f w := by
  cases w with
  | nil => simp [dataAt, applyRun, frontMap, x_mul, put, prior]
  | cons i w =>
    cases i <;> simp [dataAt, applyRun, frontMap, x_mul, put, prior, old, initial, pow_succ] <;> ring

theorem output (i : Bool) (e : ℝ) (hs : 0 < s) (hf : Decays f) (w : Word) :
    dataAt s (applyRun i e f) w = result i (decide (initial w=0)) e s⁻¹ s
      (dataAt s f w) (dataAt s (leftRun f) (false::w)) (prior s f w) := by
  rw [result, ← memory hs hf]
  cases i
  · unfold dataAt
    rw [back_action]
    simp only [old, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [front_action]
    simp only [top, Bool.true_or, ↓reduceIte]
    ring

theorem Certificate.clear (h : Certificate i e s g V) (w : Word)
    (hw : initial w = 0) (f : Series) : stored V s f w = 0 := by
  have hp : prior s f w = 0 := by
    cases w with
    | nil => rfl
    | cons i w => cases i <;> simp_all only [initial, Nat.succ_ne_zero, prior]
  simp [stored, hw, hp, Form.value, h.reset]

theorem Certificate.step (h : Certificate i e s g V) (hs : 0 < s) (hf : Decays f) (w : Word) :
    point s (applyRun i e f) w / weight (initial w) ≤
    g^2 * point s f w + stored V s f (false::w) - stored V s f w := by
  change (dataAt s (applyRun i e f) w)^2 / _ ≤
    g^2 * (dataAt s f w)^2 + stored V s f (false::w) - stored V s f w
  rw [output i e hs hf]
  unfold stored
  rw [memory hs hf w, initial, prior]
  exact h.localBound _ _ _ _

end
end Theory.KitaevCut.Renewal.Storage
