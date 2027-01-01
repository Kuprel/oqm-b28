import PackedCutData

/-!
# Splitting the packed polynomial column into smaller checks
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {n m s r p q : ℕ} {w : Cube n → ℕ}

def rowCheck (n m s r p : ℕ) (w : Cube n → ℕ) (x : Cube n) : Bool :=
  small s r m (w x) &&
    (act (2^s) n (bias s r m w) x == (if isVac n x then signed s r (m+1) p else 0))

def scalarCheck (n m s r p q : ℕ) : Bool :=
  (decide (0 < m)) && (decide (0 < s)) &&
  (decide ((7*n+5)*2^r < 2^s)) && (decide ((2^n+1)*2^r < 2^s)) &&
  small s r (m+1) p && small s r (m+1) q &&
  (digit s r q m == 0) && (decide (0 < digit s r p m)) &&
  steps (fun i =>
    (decide (0 < digit s r q i)) &&
    (decide (digit s r p i * digit s r q (i+1) < digit s r p (i+1) * digit s r q i))) m

theorem branches {f : Cube (n+1) → Bool}
    (hl : every n (f ∘ Sum.inl) = true) (hr : every n (f ∘ Sum.inr) = true) :
    every (n+1) f = true := by
  rw [every,hl,hr]; rfl

theorem all_true {f : Cube n → Bool} (h : ∀ x, f x = true) : every n f = true := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact branches (ih (fun x => h (.inl x))) (ih (fun x => h (.inr x)))

theorem assemble (hc : scalarCheck n m s r p q = true)
    (ht : sigma n (bias s r m w) = signed s r (m+1) q)
    (hr : every n (rowCheck n m s r p w) = true) :
    checked n m s r p q w = true := by
  have h := every_true hr
  simp only [rowCheck,Bool.and_eq_true] at h
  simp only [checked,scalarCheck,Bool.and_eq_true] at hc ⊢
  exact ⟨⟨⟨⟨⟨⟨hc.1.1.1,all_true (fun x => (h x).1)⟩,all_true (fun x => (h x).2)⟩,
    beq_iff_eq.mpr ht⟩,hc.1.1.2⟩,hc.1.2⟩,hc.2⟩

end
end Theory.KitaevCut.PackedCut
