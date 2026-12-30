import InsetStrictStoreIndex

/-!
# Linear combinations of packed rows
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset Guard

theorem weigh_mul (n : ℕ) (r : ℤ) (f : ℕ → ℤ) :
    r * weigh n f = weigh n (fun i => r * f i) := by
  unfold weigh
  rw [Finset.mul_sum]
  simp only [mul_left_comm r]

theorem weigh_add (n : ℕ) (f g : ℕ → ℤ) :
    weigh n f + weigh n g = weigh n (fun i => f i + g i) := by
  simp only [weigh,_root_.mul_add,sum_add_distrib]

theorem weigh_sub (n : ℕ) (f g : ℕ → ℤ) :
    weigh n f - weigh n g = weigh n (fun i => f i - g i) := by
  simp only [weigh,_root_.mul_sub,sum_sub_distrib]

theorem weave (n r : ℕ) (u : ℕ → ℤ) (g : ℕ → ℕ → ℤ) (z : ℕ → ℤ)
    (h : ∀ k < r, z k = weigh n (fun j => g j k)) :
    ∑ k ∈ range r, u k * z k =
      weigh n (fun j => ∑ k ∈ range r, u k * g j k) := by
  unfold weigh
  simp only [Finset.mul_sum]
  rw [sum_comm (s := range n) (t := range r)]
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi),weigh,Finset.mul_sum]
  simp only [mul_left_comm (u i)]

theorem weigh_mono {n i : ℕ} (hi : i < n) (z : ℤ) :
    z * place i = weigh n (fun j => if i = j then z else 0) := by
  simp [weigh,place_eq,mul_ite,hi,mul_comm]

theorem weigh_parts (n : ℕ) (g : Address → ℤ) :
    weigh (4*n+2) (fun i => g (addr n i)) =
      weigh n (fun i => g (.A i)) + (place n : ℤ) * weigh n (fun i => g (.B i)) +
      (place (2*n) : ℤ) * weigh n (fun i => g (.C i)) +
      (place (3*n) : ℤ) * g .Y + (place (3*n+1) : ℤ) * g .X +
      (place (3*n+2) : ℤ) * weigh n (fun i => g (.F i)) := by
  unfold weigh
  rw [parts n (fun i p => (base:ℤ)^i * g p)]
  simp only [place_eq,Nat.cast_pow,Nat.cast_mul,Finset.mul_sum,pow_add,mul_assoc]

variable {d : Source} {n : ℕ} {c : Table}

def component (d : Source) (n y : ℕ) (a : Address) : ℤ :=
  ∑ k ∈ range (4*n+2), get y k * entry d a (addr n k)

theorem low_eq (h : Valid d n c) (y : ℕ) :
    low n c y = weigh n (fun i => component d n y (.A i)) := by
  rw [low,total_eq,sum_add_distrib,
    weave n n (get y) (L d) (fun k => short n (c.L k))
      (fun _ hk => (h.columns hk).1.expand),
    weave n n (fun k => get y (n+k)) (K d) (fun k => short n (c.K k))
      (fun _ hk => (h.columns hk).2.1.expand),weigh_add]
  apply congrArg (weigh n)
  funext i
  rw [component,parts n (fun k p => get y k * entry d (.A i) p)]
  simp [entry]

theorem high_eq (h : Valid d n c) (y : ℕ) :
    high n c y = weigh n (fun i => component d n y (.B i)) ∧
    high n c y = weigh n (fun i => component d n y (.F i)) := by
  rw [high,total_eq,
    weave n n (fun k => get y (3*n+2+k)) (R d) (fun k => short n (c.R k))
      (fun _ hk => (h.columns hk).2.2.1.expand)]
  constructor <;> apply congrArg (weigh n) <;> funext i
  · rw [component,parts n (fun k p => get y k * entry d (.B i) p)]
    simp [entry]
  · rw [component,parts n (fun k p => get y k * entry d (.F i) p)]
    simp [entry]

end Theory.KitaevCut.Inset.Machine.StrictStorage
