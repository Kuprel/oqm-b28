import SusceptibilitySolve

/-!
# Reversing the first pin in the tail

The ground energy of the ordinary tail is subtracted throughout.
The tail has n+1 free bits.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def u (t : ℝ) (n : ℕ) := state t t n
def value (t : ℝ) (n : ℕ) := signed t t n

theorem ground (ht : 0 < t) (n : ℕ) : Good (arm t (n+1)) (u t n) (value t n) := by
  rw [← insert_end ht]; exact state_good ht ht.le n

theorem value_pos (ht : 0 < t) (n : ℕ) : 0 < value t n := signed_pos ht ht.le n

theorem u_pos (ht : 0 < t) (n : ℕ) : 0 ≤ u t n := (ground ht n).nonneg

def reversed (t : ℝ) (n : ℕ) := arm t (n+1) + (2:ℝ) • T (n+1)

def shifted (t : ℝ) (n : ℕ) :=
  arm t (n+1) * arm t (n+1) - value t n ^ 2 • (1 : Mat (n+1))

def mass (t : ℝ) (n : ℕ) :=
  shifted t n + (4:ℝ) • ((1+t) • (1 : Mat (n+1)) - J (n+1))

def barrier (t : ℝ) (n : ℕ) :=
  mass t n + (2*t+4) • J (n+1)

theorem pair_tr (n : ℕ) : (J (n+1))ᵀ = J (n+1) := by
  rw [← edge_first,Propagation.edge,transpose_mul,bit_tr,bit_tr,bits_comm]

theorem pair_sq (n : ℕ) : J (n+1) * J (n+1) = 1 := by
  rw [← edge_first,Propagation.edge,Matrix.mul_assoc,
    ← Matrix.mul_assoc (bit (n+1) (0+1)),bits_comm (n+1) (0+1) 0,
    Matrix.mul_assoc (bit (n+1) 0),bit_sq,mul_one,bit_sq]

theorem reversed_tr (ht : 0 < t) (n : ℕ) : (reversed t n)ᵀ = reversed t n := by
  rw [reversed,transpose_add,(endpoint ht n).dsym,transpose_smul,(endpoint ht n).tsym]

theorem mass_eq (ht : 0 < t) (n : ℕ) :
    mass t n = reversed t n * reversed t n - value t n ^ 2 • 1 := by
  have h := endpoint ht n
  have e : reversed t n * reversed t n =
      arm t (n+1) * arm t (n+1) +
      (2:ℝ) • (arm t (n+1) * T (n+1) + T (n+1) * arm t (n+1)) +
      (4:ℝ) • (T (n+1) * T (n+1)) := by
    rw [reversed]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    module
  rw [e,h.anti,h.tsq,mass,shifted]
  module

theorem mass_tr (ht : 0 < t) (n : ℕ) : (mass t n)ᵀ = mass t n := by
  rw [mass_eq ht,transpose_sub,transpose_mul,reversed_tr ht,transpose_smul,transpose_one]

theorem mass_low (ht : 0 < t) (n : ℕ) : Lower (mass t n) (4*t) := by
  intro v
  have a := (ground ht n).least v
  rw [q_eq (endpoint ht n).dsym] at a
  rw [mass,shifted]
  simp only [add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_sub,
    dotProduct_smul,smul_eq_mul]
  linarith only [a,(endpoint ht n).jle v]

theorem mass_neg (ht : 0 < t) (n : ℕ) : Neg (mass t n) := by
  intro x y h
  rw [mass,shifted]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne h,smul_eq_mul]
  linarith only [(endpoint ht n).neg x y h,(endpoint ht n).jpos x y]

theorem mass_ground (ht : 0 < t) (n : ℕ) :
    mass t n *ᵥ u t n =
      (4*(1+t)) • u t n - (4:ℝ) • (J (n+1) *ᵥ u t n) := by
  rw [mass,shifted,add_mulVec,sub_mulVec,(ground ht n).sq,smul_mulVec,one_mulVec,
    sub_self,zero_add,smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec]
  module

theorem barrier_neg (ht : 0 < t) (n : ℕ) : Neg (barrier t n) := by
  have h := (has_site ht n).choose_spec
  have e : Neg (arm t (n+1)*arm t (n+1) + (2*t) • J (n+1)) := by
    intro x y he
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,arm_succ]
    erw [P_sq h,one_mul t]
    rcases x with i|i <;> rcases y with j|j
    · have hne : i ≠ j := by intro z;subst j;contradiction
      change (arm t n * arm t n + t^2 • (1 : Mat n)) i j + 2*t*0 ≤ 0
      simpa [Matrix.one_apply,hne] using h.neg i j hne
    · change -(2*t)*T n i j + 2*t*T n i j ≤ 0
      linarith
    · change -(2*t)*T n i j + 2*t*T n i j ≤ 0
      linarith
    · have hne : i ≠ j := by intro z;subst j;contradiction
      change (arm t n * arm t n + (4:ℝ) • ((1+t) • (1 : Mat n) - (has_site ht n).choose) +
        t^2 • (1 : Mat n)) i j + 2*t*0 ≤ 0
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne hne,smul_eq_mul]
      linarith only [h.neg i j hne,h.jpos i j]
  intro x y hne
  have a := e x y hne
  rw [barrier,mass,shifted]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne hne,smul_eq_mul] at a ⊢
  linarith only [a]

end
end Theory.KitaevCut.Susceptibility
