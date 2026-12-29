import TrialTransfer
import Kitaev.Cut.Cert

/-!
Evaluate matrix polynomials on a column of powers of two. Bounds on
intermediate coefficients justify reading inequalities from each row.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Trial
open Matrix Finset Block Cert
noncomputable section

inductive E where
  | unit
  | rows (s : ℕ) (a : Code) (tr : Bool)
  | scale (k : ℤ) (x : E)
  | add (x y : E)
  | sub (x y : E)
  | mul (x y : E)

namespace E

variable {w n : ℕ} {x y : E} {β : ℤ} {v : ℕ → ℤ} {V : Sq (Fin n)}

def read (s : ℕ) (a : Code) (tr : Bool) (i j : ℕ) :=
  cond tr (en (s+1) s (a j) i) (en (s+1) s (a i) j)

theorem read_bound (s : ℕ) (a : Code) (tr : Bool) (i j : ℕ) :
    |read s a tr i j| ≤ 2^s := by cases tr <;> apply en_le

def real (n : ℕ) : E → Sq (Fin n)
  | unit => 1
  | rows s a tr => Matrix.of fun i j => (read s a tr i j : ℝ)
  | scale k e => (k : ℝ) • e.real n
  | add a b => a.real n + b.real n
  | sub a b => a.real n - b.real n
  | mul a b => a.real n * b.real n

def act (n : ℕ) : E → (ℕ → ℤ) → ℕ → ℤ
  | unit, f => f
  | rows s a tr, f => fun i => total (fun j => Int.mul (read s a tr i j) (f j)) n
  | scale k e, f => fun i => Int.mul k (act n e f i)
  | add a b, f => fun i => Int.add (act n a f i) (act n b f i)
  | sub a b, f => fun i => Int.sub (act n a f i) (act n b f i)
  | mul a b, f => act n a (act n b f)

def cost (n : ℕ) : E → ℤ → ℤ
  | unit, t => t
  | rows s _ _, t => n*((2:ℤ)^s*t)
  | scale k e, t => |k| * cost n e t
  | add a b, t | sub a b, t => cost n a t + cost n b t
  | mul a b, t => cost n a (cost n b t)

def Encodes (w : ℕ) (v : ℕ → ℤ) (V : Sq (Fin n)) (β : ℤ) : Prop :=
  ∃ r : ℕ → ℕ → ℤ, (∀ i < n, Rep w n (v i) (r i) β) ∧
    ∀ i j : Fin n, (r i j : ℝ) = V i j

def basic (w i : ℕ) : ℤ := Int.ofNat (Nat.pow 2 (Nat.mul w i))

theorem initial (w n : ℕ) : Encodes w (basic w) (1 : Sq (Fin n)) 1 := by
  refine ⟨fun i j => if j = i then 1 else 0, fun i hi => ?_, ?_⟩
  · simpa only [show ∀ a : ℤ, Int.mul 1 a = a from one_mul, basic] using
      (Rep.single (w := w) hi (c := 1) (β := 1) (by norm_num))
  · intro i j
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]

theorem correct (e : E) (h : Encodes w v V β) :
    Encodes w (act n e v) (e.real n * V) (cost n e β) := by
  induction e generalizing v V β with
  | unit => simpa only [real, act, cost, one_mul] using h
  | rows s a tr =>
    obtain ⟨r,h,hr⟩ := h
    refine ⟨fun i j => ∑ k ∈ range n, read s a tr i k * r k j,
      fun i hi => Rep.total fun k hk => Rep.smul (read_bound s a tr i k) (h k hk), ?_⟩
    intro i j
    simp only [real, Int.cast_sum, Int.cast_mul]
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hr]
    rfl
  | scale k e ih =>
    obtain ⟨r,h,hr⟩ := ih h
    refine ⟨fun i j => k * r i j, fun i hi => (h i hi).smul (le_refl _), ?_⟩
    intro i j
    simp only [real, Matrix.smul_mul, Int.cast_mul, hr]
    rfl
  | add a b ha hb =>
    obtain ⟨r,p,q⟩ := ha h
    obtain ⟨r',p',q'⟩ := hb h
    refine ⟨fun i j => r i j + r' i j, fun i hi => (p i hi).add (p' i hi), ?_⟩
    intro i j
    simp only [real, Matrix.add_mul, Int.cast_add, q, q']
    rfl
  | sub a b ha hb =>
    obtain ⟨r,p,q⟩ := ha h
    obtain ⟨r',p',q'⟩ := hb h
    refine ⟨fun i j => r i j - r' i j, fun i hi => (p i hi).sub (p' i hi), ?_⟩
    intro i j
    simp only [real, Matrix.sub_mul, Int.cast_sub, q, q']
    rfl
  | mul a b ha hb =>
    rw [act, real, cost, Matrix.mul_assoc]
    exact ha (hb h)

def mask (w n : ℕ) := geo w (2^(w-1)) n

def close (w n k : ℕ) (z : ℤ) : Bool :=
  let c := Int.ofNat (geo w k n)
  nonneg (mask w n) (Int.add c z) && nonneg (mask w n) (Int.sub c z)

def ok (w n k : ℕ) (e : E) : Bool :=
  every (fun i => close w n k (act n e (basic w) i)) n

theorem close_sound {k : ℕ} {z : ℤ} {r : ℕ → ℤ} (hw : 0 < w)
    (h : Rep w n z r β) (hb : (k:ℤ)+β < 2^(w-1)) (ok : close w n k z = true) :
    ∀ j < n, |r j| ≤ k := by
  have c : Rep w n (Int.ofNat (geo w k n)) (fun _ => k) k := by
    refine ⟨?_, fun j _ => by simp⟩
    change ((geo w k n : ℕ):ℤ) = _
    rw [geo_eq hw]
    push_cast
    rfl
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
  intro j hj
  have lo := nonneg_sound hw (c.add h) hb p j hj
  have hi := nonneg_sound hw (c.sub h) hb q j hj
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem entry_bound (w n k : ℕ) (e : E) (hw : 0 < w)
    (hb : (k:ℤ)+cost n e 1 < 2^(w-1)) (ho : ok w n k e = true) :
    ∀ i j : Fin n, |(e.real n) i j| ≤ k := by
  obtain ⟨r,h,hr⟩ := correct e (initial w n)
  rw [Matrix.mul_one] at hr
  intro i j
  rw [← hr i j]
  exact_mod_cast close_sound hw (h i i.isLt) hb (every_eq ho i i.isLt) j j.isLt

end E

/-- An entry bound around a scalar matrix controls all quadratic forms. -/
theorem absolute {n : ℕ} (M : Sq (Fin n)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, |M i j| ≤ b) (x : Fin n → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ (n:ℝ)*b*(x ⬝ᵥ x) := by
  change |∑ i, x i * ∑ j, M i j * x j| ≤ _
  simp only [mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, |x i * (M i j*x j)| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, b/2*(x i*x i + x j*x j) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [mul_left_comm, abs_mul]
      refine (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)).trans ?_
      have m : |x i*x j| ≤ (x i*x i + x j*x j)/2 := by
        apply abs_le.mpr
        constructor
        · nlinarith [sq_nonneg (x i+x j)]
        · nlinarith [sq_nonneg (x i-x j)]
      exact (mul_le_mul_of_nonneg_left m hb).trans (by exact le_of_eq (by ring))
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        dotProduct]
      ring_nf
      rw [← Finset.sum_mul]
      ring

def E.shifted (n k : ℕ) (e : E) := E.sub e (E.scale (Int.ofNat (n*k)) E.unit)

theorem E.positive (w n k : ℕ) (e : E) (hw : 0 < w)
    (hb : (k:ℤ)+cost n (shifted n k e) 1 < 2^(w-1))
    (ho : ok w n k (shifted n k e) = true) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ e.real n *ᵥ x := by
  have h := (abs_le.mp (absolute _ (Nat.cast_nonneg _) (entry_bound w n k _ hw hb ho) x)).1
  simp only [shifted, real, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Int.ofNat_eq_natCast] at h
  push_cast at h
  linarith

end
end Theory.KitaevCut.Trial
