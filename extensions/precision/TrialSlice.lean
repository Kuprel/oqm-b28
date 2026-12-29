import TrialSound

/-!
Check a range of columns of a matrix polynomial at a time.
The initial powers of two label the selected columns consecutively.
All other components of the initial vector vanish.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial
open Matrix Finset Block Cert
noncomputable section
namespace E

variable {n w l m r k : ℕ} {e : E}

/-- Choose the digit or its complement, according to the sign of the factor. -/
def posTerm (s d : ℕ) (x : ℤ) : ℕ :=
  match x with
  | .ofNat x => cond (Nat.beq x 0) 0 (Nat.mul d x)
  | .negSucc x => Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ s)) d) (Nat.succ x)

def naturalSum (v : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun j t => Nat.add (v j) t) n

def digit (s : ℕ) (a : Code) (tr : Bool) (i j : ℕ) :=
  cond tr (di (s+1) s (a j) i) (di (s+1) s (a i) j)

def fast (n : ℕ) : E → (ℕ → ℤ) → ℕ → ℤ
  | unit, f => f
  | rows s a tr, f => fun i => Int.subNatNat
      (naturalSum (fun j => posTerm s (digit s a tr i j) (f j)) n)
      (Nat.mul (Nat.pow 2 s) (naturalSum (fun j => Int.natAbs (f j)) n))
  | scale k e, f => fun i => Int.mul k (fast n e f i)
  | add a b, f => fun i => Int.add (fast n a f i) (fast n b f i)
  | sub a b, f => fun i => Int.sub (fast n a f i) (fast n b f i)
  | mul a b, f => fast n a (fast n b f)

theorem posTerm_eq {s d : ℕ} (hd : d < 2^(s+1)) (x : ℤ) :
    (posTerm s d x : ℤ) - 2^s*x.natAbs = (d - (2:ℤ)^s)*x := by
  cases x with
  | ofNat r =>
    have e : posTerm s d (.ofNat r) = d*r := by
      unfold posTerm
      cases r with
      | zero => simp
      | succ n => rfl
    rw [e]
    change ((d*r:ℕ):ℤ) - 2^s*(r:ℤ) = ((d:ℤ)-2^s)*r
    push_cast
    ring
  | negSucc r =>
    change (((2^(s+1)-d)*(r+1):ℕ):ℤ) - 2^s*((r+1:ℕ):ℤ) = ((d:ℤ)-2^s)*Int.negSucc r
    rw [Int.negSucc_eq, Nat.cast_mul, Nat.cast_sub hd.le]
    push_cast
    ring

theorem natural_eq (f : ℕ → ℕ) (n : ℕ) : (naturalSum f n : ℤ) = ∑ j ∈ range n, (f j : ℤ) := by
  induction n with
  | zero => simp [naturalSum]
  | succ n ih =>
    change ((f n + naturalSum f n : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, sum_range_succ, add_comm]

theorem fast_eq (e : E) (n : ℕ) : fast n e = act n e := by
  induction e with
  | rows s a t =>
    funext f i
    simp only [fast, act, Int.subNatNat_eq_coe, show ∀ a b : ℕ, Nat.mul a b = a*b from fun _ _ => rfl,
      show Nat.pow 2 s = (2:ℕ)^s from rfl, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      natural_eq, total_eq, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have h : digit s a t i j < 2^(s+1) := by cases t <;> apply di_lt
    rw [posTerm_eq h]
    change _ = read s a t i j * f j
    cases t <;> simp [read, digit, en_eq]
  | unit => rfl
  | scale s a ha => simp [fast, act, ha]
  | add a b ha hb | sub a b ha hb | mul a b ha hb => simp [fast, act, ha, hb]

def pick (w l r i : ℕ) : ℤ :=
  cond (Nat.ble l i && Nat.blt i r) (basic w (Nat.sub i l)) 0

def columns (n l r : ℕ) : Sq (Fin n) :=
  Matrix.of fun i j => if l ≤ i.val ∧ i.val < r ∧ j.val = i.val-l then 1 else 0

theorem pick_ok (w n l r : ℕ) :
    Encodes w (pick w l r) (columns n l r) 1 := by
  refine ⟨fun i j => if l ≤ i ∧ i < r ∧ j = i-l then 1 else 0, fun i hi => ?_, ?_⟩
  · by_cases h : l ≤ i ∧ i < r
    · have t : i-l < n := by omega
      simpa [pick, h.1, h.2, basic, show ∀ a : ℤ, Int.mul 1 a = a from one_mul] using
        (Rep.single (w := w) t (c := 1) (β := 1) (by norm_num))
    · have neg : (Nat.ble l i && Nat.blt i r) = false := by
        apply Bool.eq_false_iff.mpr
        intro t
        apply h
        simpa using t
      rw [pick, neg]
      refine (Rep.zero.mono (by norm_num)).congr ?_
      intro j _
      change (0:ℤ) = if l ≤ i ∧ i < r ∧ j = i-l then 1 else 0
      split_ifs <;> first | rfl | omega
  · intro i j
    simp [columns]

def test (w n k l r : ℕ) (e : E) : Bool :=
  every (fun i => close w n k (fast n e (pick w l r) i)) n

def RangeBound (n k l r : ℕ) (e : E) : Prop :=
  ∀ i j : Fin n, l ≤ j.val → j.val < r → |(e.real n) i j| ≤ k

theorem piece (w n k l r : ℕ) (e : E) (hw : 0 < w)
    (hb : (k:ℤ)+cost n e 1 < 2^(w-1)) (ho : test w n k l r e = true) :
    RangeBound n k l r e := by
  unfold test at ho
  rw [fast_eq] at ho
  obtain ⟨y,h,hr⟩ := correct e (pick_ok w n l r)
  intro i j a b
  let u : Fin n := ⟨j.val-l, by omega⟩
  have col : ∀ s : Fin n, columns n l r s u = if s = j then 1 else 0 := by
    intro s
    simp only [columns, of_apply, u, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  have p : (y i u : ℝ) = e.real n i j := by
    rw [hr, Matrix.mul_apply]
    simp [col]
  rw [← p]
  exact_mod_cast close_sound hw (h i i.isLt) hb (every_eq ho i i.isLt) u u.isLt

theorem join (a : RangeBound n k l m e) (b : RangeBound n k m r e) :
    RangeBound n k l r e := by
  intro i j hj hk
  rcases lt_or_ge j.val m with h|h
  · exact a i j hj h
  · exact b i j h hk

theorem positive_sliced (h : RangeBound n k 0 n (shifted n k e)) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ e.real n *ᵥ x := by
  have t := (abs_le.mp (absolute _ (Nat.cast_nonneg k)
    (fun i j => h i j (Nat.zero_le _) j.isLt) x)).1
  simp only [shifted, real, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Int.ofNat_eq_natCast] at t
  push_cast at t
  linarith

end E

theorem Ink.sliced (p q : Ink) (n : ℕ) {kg kr : ℕ} {a b z : ℤ} (hb : (0:ℝ) < b)
    (gg : E.RangeBound n kg 0 n (E.shifted n kg p.gram))
    (rr : E.RangeBound n kr 0 n (E.shifted n kr (p.residual q a b z))) :
    Ink.Checked p q n a b z := by
  refine ⟨p.gram_ok n (E.positive_sliced gg), fun x => ?_⟩
  have m := E.positive_sliced rr x
  rw [p.poly q n (e := (a:ℝ)/b) (div_mul_cancel₀ _ hb.ne').symm
    (div_mul_cancel₀ _ Ink.dp.ne').symm, smul_mulVec, dotProduct_smul, smul_eq_mul] at m
  exact nonneg_of_mul_nonneg_right m (by have := Ink.dp; positivity)

end
end Theory.KitaevCut.Trial
