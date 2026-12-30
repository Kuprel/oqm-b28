import DigitPack

/-!
# Checking all signs in one integer

In a field of 128 bits, adding $2^{127}$ to a signed value of absolute
value less than $2^{127}$ makes the high bit record nonnegativity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

def collect (x : Fin m → ℤ) : ℤ :=
  ∑ i, (2:ℤ)^(128*i.val) * x i

theorem cast_pk (m : ℕ) (z : ℕ → ℕ) :
    (pk z m:ℤ) = collect (m := m) (fun i => z i.val) := by
  rw [pk,← Fin.sum_univ_eq_sum_range (fun i => z i * 2^(128*i)) m]
  simp [collect,mul_comm]

theorem cast_broadcast (m z : ℕ) : (broadcast m z:ℤ) = collect (m := m) (fun _ => z) := by
  rw [broadcast_eq,cast_pk]

def field (x : ℕ) (i : Fin m) : ℤ := (dig x i.val:ℤ) - 2^50

theorem field_short {x : ℕ} (h : checkSmall m x = true) (i : Fin m) :
    |field x i| ≤ (2:ℤ)^50 := by
  have hi := (checkSmall_true h).2 i.val i.isLt
  rw [field,abs_le]
  constructor <;> omega

theorem field_eq {x : ℕ} (h : checkSmall m x = true) :
    (x:ℤ) - broadcast m (2^50) = collect (m := m) (field x) := by
  rw [cast_broadcast]
  have he : (x:ℤ) = collect (m := m) (fun i => (dig x i.val:ℤ)) :=
    (congrArg Int.ofNat (unpack x m (checkSmall_true h).1)).symm.trans (cast_pk _ _)
  conv_lhs => lhs; rw [he]
  simp only [collect,field,mul_sub,Finset.sum_sub_distrib,Nat.cast_pow,Nat.cast_ofNat]

def checkSigns (m : ℕ) (z : ℤ) : Bool :=
  let hi := broadcast m (2^127)
  ((z + (hi:ℤ)).toNat &&& hi) == hi

theorem checkSigns_true (x : Fin m → ℤ) (hx : ∀ i, |x i| ≤ (2:ℤ)^116)
    (h : checkSigns m (collect x) = true) : ∀ i, 0 ≤ x i := by
  let f : ℕ → ℕ := fun j => if hj : j < m then (x ⟨j,hj⟩ + 2^127).toNat else 0
  have hf (i : Fin m) : (f i.val:ℤ) = x i + 2^127 := by
    have a := (abs_le.mp (hx i)).1
    simp only [f,dite_eq_left i.isLt,Fin.eta]
    apply Int.toNat_of_nonneg
    omega
  have hf' (j : ℕ) (hj : j < m) : f j < 2^128 := by
    have hi : (f j:ℤ) = x ⟨j,hj⟩ + 2^127 := hf ⟨j,hj⟩
    have a := (abs_le.mp (hx ⟨j,hj⟩)).2
    omega
  have e : collect x + (broadcast m (2^127):ℤ) = (pk f m:ℤ) := by
    rw [cast_pk,cast_broadcast]
    simp only [collect,hf,mul_add,Finset.sum_add_distrib,Nat.cast_pow,Nat.cast_ofNat]
  have mask : (collect x + (broadcast m (2^127):ℤ)).toNat &&& broadcast m (2^127) =
      broadcast m (2^127) := Nat.eq_of_beq_eq_true h
  rw [e,Int.toNat_natCast,broadcast_eq] at mask
  intro i
  have d := congrArg (fun y => dig y i.val) mask
  rw [dig_and,dig_pk hf' i.isLt,dig_pk (f := fun _ => 2^127) (fun _ _ => by norm_num) i.isLt] at d
  have le := Nat.and_le_left (n := f i.val) (m := 2^127)
  rw [d] at le
  have a := hf i
  omega

end
end Theory.KitaevCut.Products.Rays
