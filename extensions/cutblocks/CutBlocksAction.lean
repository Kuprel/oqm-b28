import CutBlocksAxes

/-!
# Correctness of the signed charge across block boundaries
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {c : ℕ} {W V U R : Cube c → ℕ}

def headBlock (k : ℕ) : ∀ c, (Cube c → ℕ) → Cube c → ℕ
  | 0, W, _ => swap width k 0 (W ())
  | c+1, W, i => W (flipHead (c+1) i)

theorem eval_headBlock (hw : Bounded k c W) (i : Cube c) :
    ev width (fun j => join k c W (flipHead (k+c) (link k c i j))) = headBlock k c W i := by
  cases c with
  | zero =>
    cases i
    have e (j : Cube k) :
        join k 0 W (flipHead (k+0) (link k 0 () j)) =
        raw width k (perm width k 0 (W ())) j := by
      change raw width k (W ()) (flipHead k j) = _
      rw [raw,raw,dig_perm (by decide) (Nat.zero_le k),flipH]
    simp only [e,headBlock,swap_eq (s := width) (by decide),ev_raw (perm_lt (by decide) (hw ()) 0)]
  | succ c =>
    have f (j : Cube k) : flipHead (k+(c+1)) (link k (c+1) i j) =
        link k (c+1) (flipHead (c+1) i) j := by cases i <;> rfl
    simp only [f,eval_join hw,headBlock]

noncomputable def blockCharge (k : ℕ) (p L : ℤ) : ∀ c, (Cube c → ℕ) → Cube c → ℤ
  | 0, W, _ => actFast k (W ()) p L
  | c+1, W, x => Sum.elim
    (fun i => blockCharge k p L c (W ∘ Sum.inl) i + p * ↑(W (Sum.inr i)))
    (fun i => p * ↑(W (Sum.inl i)) - blockCharge k p L c (W ∘ Sum.inr) i -
      2 * L * ↑(headBlock k c (W ∘ Sum.inr) i)) x

theorem mixL (p L : ℤ) (v : Cube (n+1) → ℤ) (x : Cube n) :
    mix p L v (Sum.inl x) = mix (n := n) p L (v ∘ Sum.inl) x + p*v (Sum.inr x) := by
  simp only [mix,inc,act,Sum.elim_inl];ring

theorem mixR (p L : ℤ) (v : Cube (n+1) → ℤ) (x : Cube n) :
    mix p L v (Sum.inr x) = p*v (Sum.inl x) - mix (n := n) p L (v ∘ Sum.inr) x -
      2*L*v (Sum.inr (flipHead n x)) := by
  simp only [mix,inc,act,Sum.elim_inr];ring

theorem eval_block (hw : Bounded k c W) (p L : ℤ) (i : Cube c) :
    ev width (fun j => mix p L (join k c W) (link k c i j)) = blockCharge k p L c W i := by
  induction c with
  | zero =>
    cases i
    change ev width (mix p L (raw width k (W ()))) = actFast k (W ()) p L
    rw [actFast_eq,ev_mix (by decide) (hw ())]
  | succ c ih =>
    have hl : Bounded k c (W ∘ Sum.inl) := fun i => hw (Sum.inl i)
    have hr : Bounded k c (W ∘ Sum.inr) := fun i => hw (Sum.inr i)
    cases i with
    | inl i =>
      have e (j : Cube k) : mix p L (join k (c+1) W) (link k (c+1) (Sum.inl i) j) =
          mix p L (join k c (W ∘ Sum.inl)) (link k c i j) +
          p * join k c (W ∘ Sum.inr) (link k c i j) :=
        mixL (n := k+c) p L (join k (c+1) W) (link k c i j)
      simp only [e,ev_add,ev_mul,ih hl,eval_join hr,blockCharge,Sum.elim_inl]
      rfl
    | inr i =>
      have e (j : Cube k) : mix p L (join k (c+1) W) (link k (c+1) (Sum.inr i) j) =
          p * join k c (W ∘ Sum.inl) (link k c i j) -
          mix p L (join k c (W ∘ Sum.inr)) (link k c i j) -
          2*L*join k c (W ∘ Sum.inr) (flipHead (k+c) (link k c i j)) :=
        mixR (n := k+c) p L (join k (c+1) W) (link k c i j)
      simp only [e,ev_sub,ev_mul,ih hr,eval_join hl,eval_headBlock hr,blockCharge,Sum.elim_inr]
      rfl


end
end Theory.KitaevCut.CutBits
