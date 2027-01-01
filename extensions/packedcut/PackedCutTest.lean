import PackedCutZero

/-!
# Arithmetic checks on proposed columns
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

noncomputable def every : ∀ n, (Cube n → Bool) → Bool
  | 0, p => p ()
  | n+1, p => every n (p ∘ Sum.inl) && every n (p ∘ Sum.inr)

noncomputable def isVac : ∀ n, Cube n → Bool
  | 0 => fun _ => true
  | n+1 => Sum.elim (isVac n) (fun _ => false)

noncomputable def sigma : ∀ n, (Cube n → ℤ) → ℤ
  | 0, v => v ()
  | n+1, v => sigma n (v ∘ Sum.inl) + sigma n (v ∘ Sum.inr)

noncomputable def steps (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => p m && steps p m

def bias (s r m : ℕ) (w : Cube n → ℕ) : Cube n → ℤ :=
  fun x => signed s r m (w x)

def rows (s r m : ℕ) (w : Cube n → ℕ) (i : ℕ) : Cube n → ℤ :=
  fun x => if i < m then digit s r (w x) i else 0

def checked (n m s r p q : ℕ) (w : Cube n → ℕ) : Bool :=
  (decide (0 < m)) && (decide (0 < s)) &&
  (decide ((7*n+5)*2^r < 2^s)) && (decide ((2^n+1)*2^r < 2^s)) &&
  small s r (m+1) p && small s r (m+1) q &&
  every n (fun x => small s r m (w x)) &&
  every n (fun x => act (2^s) n (bias s r m w) x ==
    (if isVac n x then signed s r (m+1) p else 0)) &&
  (sigma n (bias s r m w) == signed s r (m+1) q) &&
  (digit s r q m == 0) && (decide (0 < digit s r p m)) &&
  steps (fun i =>
    (decide (0 < digit s r q i)) &&
    (decide (digit s r p i * digit s r q (i+1) < digit s r p (i+1) * digit s r q i))) m

theorem every_true {p : Cube n → Bool} (hp : every n p = true) (x : Cube n) : p x = true := by
  induction n with
  | zero => cases x; exact hp
  | succ n ih =>
    rw [every,Bool.and_eq_true] at hp
    cases x with
    | inl x => exact ih hp.1 x
    | inr x => exact ih hp.2 x

theorem isVac_true (n : ℕ) (x : Cube n) : isVac n x = true ↔ x = vac n := by
  induction n with
  | zero => cases x; exact iff_of_true rfl rfl
  | succ n ih =>
    cases x with
    | inl x =>
      change isVac n x = true ↔ Sum.inl x = (Sum.inl (vac n) : Cube n ⊕ Cube n)
      rw [ih,Sum.inl.injEq]
    | inr x =>
      change false = true ↔ Sum.inr x = (Sum.inl (vac n) : Cube n ⊕ Cube n)
      simp

theorem sigma_sum (n : ℕ) (v : Cube n → ℤ) : sigma n v = ∑ x, v x := by
  induction n with
  | zero =>
    change v () = ∑ x : Unit, v x
    erw [Fintype.sum_unique]
  | succ n ih =>
    change sigma n (v ∘ Sum.inl) + sigma n (v ∘ Sum.inr) = ∑ x : Cube n ⊕ Cube n, v x
    rw [ih,ih]
    erw [Fintype.sum_sum_type]
    rfl

theorem sigma_le (n : ℕ) (v : Cube n → ℤ) {u : ℤ} (h : ∀ x, |v x| ≤ u) :
    |sigma n v| ≤ 2^n*u := by
  induction n with
  | zero => simpa [sigma] using h ()
  | succ n ih =>
    rw [sigma,pow_succ]
    refine (abs_add_le _ _).trans ((add_le_add (ih _ (fun _ => h _))
      (ih _ (fun _ => h _))).trans ?_)
    linarith

theorem steps_true {p : ℕ → Bool} (hp : steps p m = true) : ∀ i < m, p i = true := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [steps,Bool.and_eq_true] at hp
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · exact ih hp.2 i h
    · exact hp.1

variable {w : Cube n → ℕ}

theorem rows_top (s r m : ℕ) (w : Cube n → ℕ) : rows s r m w m = 0 := by
  funext x
  simp [rows]

theorem rows_le (hb : 2*2^r < 2^s) (hw : ∀ x, small s r m (w x) = true)
    (i : ℕ) (x : Cube n) : |rows s r m w i x| ≤ (2:ℤ)^r := by
  unfold rows
  split
  · exact digit_le hb (hw x) ‹_›
  · rw [abs_zero]; positivity

theorem rows_curve (hs : 0 < s) (hb : 2*2^r < 2^s) (hw : ∀ x, small s r m (w x) = true) :
    curve m (realCol (rows s r m w)) (2^s) = vec (bias s r m w) := by
  funext x
  rw [curve,Finset.sum_apply]
  change _ = (signed s r m (w x):ℝ)
  rw [signed_sum hs hb (hw x)]
  refine sum_congr rfl fun i hi => ?_
  simp only [Pi.smul_apply,smul_eq_mul,realCol,vec,rows,ite_eq_left (Finset.mem_range.mp hi)]

end
end Theory.KitaevCut.PackedCut
