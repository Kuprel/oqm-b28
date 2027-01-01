import LaneBounds

/-!
# The packed identity and the matrix of charge directions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def pulse (n : ℕ) (i : Cube n) := 10000000000000 <<< place n i

def delta (i j : Cube n) : ℤ := if i = j then 10000000000000 else 0

theorem pack_zero (n : ℕ) : pack n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack_succ,ih,mul_zero,add_zero]

theorem pulse_eq (n : ℕ) (i : Cube n) : (pulse n i:ℤ) = pack n (delta i) := by
  induction n with
  | zero =>
    cases i
    change (10000000000000:ℤ) = delta (n:=0) () ()
    simp [delta]; rfl
  | succ n ih =>
    rw [pack_succ]
    cases i with
    | inl i =>
      have h : (fun j : Cube n => delta (n:=n+1) (.inl i) (.inl j)) = delta i := by
        funext j
        by_cases h : i = j
        · subst j; simp [delta]; rfl
        have he : (Sum.inl i : Cube (n+1)) ≠ Sum.inl j := fun h' => h (Sum.inl.inj h')
        simp [delta,h]
        exact he
      have h' : (fun j : Cube n => delta (n:=n+1) (.inl i) (.inr j)) = fun _ => 0 := by
        funext j
        simp [delta]
      erw [h,h',pack_zero,mul_zero,add_zero,← ih]
      rfl
    | inr i =>
      have h : (fun j : Cube n => delta (n:=n+1) (.inr i) (.inr j)) = delta i := by
        funext j
        by_cases h : i = j
        · subst j; simp [delta]; rfl
        have he : (Sum.inr i : Cube (n+1)) ≠ Sum.inr j := fun h' => h (Sum.inr.inj h')
        simp [delta,h]
        exact he
      have h' : (fun j : Cube n => delta (n:=n+1) (.inr i) (.inl j)) = fun _ => 0 := by
        funext j
        simp [delta]
      erw [h,h',pack_zero,zero_add,← ih]
      change ((10000000000000 <<< (width n + place n i) : ℕ):ℤ) = _
      rw [pulse,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_add,size]
      push_cast
      ring

theorem delta_mul (a d c : ℤ) (x : Cube n → ℤ) (i : Cube n) :
    applyInt a d n (fun j => c * x j) i = c * applyInt a d n x i := by
  induction n with
  | zero => erw [applyInt,applyInt]; ring
  | succ n ih =>
    cases i with
    | inl i =>
      erw [applyInt,ih (fun j => x (.inl j))]
      change _ = c * (applyInt a d n (fun j => x (.inl j)) i + a*x (.inr i))
      ring
    | inr i =>
      erw [applyInt,ih (fun j => x (.inr j))]
      change _ = c * (a*x (.inl i) - applyInt a d n (fun j => x (.inr j)) i -
        2*d*x (.inr (flipHead n i)))
      ring

theorem delta_col (j : Cube n) :
    (fun i => delta i j) = fun i => 10000000000000 * basis j i := by
  funext i
  simp [delta,basis]

end
end Theory.KitaevCut.Lane
