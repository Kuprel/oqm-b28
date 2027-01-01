import CutDotProduct

/-!
# Reverse the slots by flipping each bit of the address
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.CutDot
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

noncomputable def crossBits (n : ℕ) : ℕ → ℕ → Cube n → Cube n
  | _, 0, x => x
  | j, m+1, x => crossBits n (j+1) m (flip n j x)

noncomputable def shuffle (n : ℕ) (X : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => X
  | j, m+1 => perm width n j (shuffle n X (j+1) m)

theorem cross_left (x : Cube n) (j m : ℕ) :
    crossBits (n+1) (j+1) m (Sum.inl x) = Sum.inl (crossBits n j m x) := by
  induction m generalizing j x with
  | zero => rfl
  | succ m ih => simp only [crossBits,flipL,ih]; rfl

theorem cross_right (x : Cube n) (j m : ℕ) :
    crossBits (n+1) (j+1) m (Sum.inr x) = Sum.inr (crossBits n j m x) := by
  induction m generalizing j x with
  | zero => rfl
  | succ m ih => simp only [crossBits,flipR,ih]; rfl

theorem cross_index (x : Cube n) :
    index n (crossBits n 0 n x) = 2^n-1 - index n x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    cases x with
    | inl x =>
      change index (n+1) (crossBits (n+1) (0+1) n (Sum.inr x)) = _
      rw [cross_right,ixR,ixL,ih,pow_succ]
      have := index_lt x
      omega
    | inr x =>
      change index (n+1) (crossBits (n+1) (0+1) n (Sum.inl x)) = _
      rw [cross_left,ixL,ixR,ih,pow_succ]
      have := index_lt x
      omega

theorem cross_twice (x : Cube n) : crossBits n 0 n (crossBits n 0 n x) = x := by
  apply index_injective
  rw [cross_index,cross_index]
  have := index_lt x
  omega

theorem slots (h : j+m ≤ n) (x : Cube n) (X : ℕ) :
    raw width n (shuffle n X j m) x = raw width n X (crossBits n j m x) := by
  induction m generalizing j x with
  | zero => rfl
  | succ m ih =>
    rw [shuffle,crossBits,← ih (j := j+1) (by omega)]
    exact congrArg Int.ofNat (dig_perm (s := width) (j := j) (by decide) (by omega) x _)

theorem limit (h : j+m ≤ n) (hx : X < 2^(width*2^n)) :
    shuffle n X j m < 2^(width*2^n) := by
  induction m generalizing j with
  | zero => exact hx
  | succ m ih =>
    rw [shuffle]
    exact perm_lt (by decide) (ih (j := j+1) (by omega)) j

theorem reversed (hx : X < 2^(width*2^n)) :
    backward (raw width n X) = (shuffle n X 0 n : ℤ) := by
  rw [← ev_raw (limit (j := 0) (m := n) (by omega) hx),backward,ev]
  apply sum_bij (fun x _ => crossBits n 0 n x) (fun _ _ => Finset.mem_univ _)
  · intro x _ y _ h
    simpa only [cross_twice] using congrArg (crossBits n 0 n) h
  · intro y _
    exact ⟨_,Finset.mem_univ _,cross_twice y⟩
  · intro x _
    rw [cross_index,slots (by omega),cross_twice]
    rfl

end
end Theory.KitaevCut.CutDot
