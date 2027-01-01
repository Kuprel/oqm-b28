import CutShiftMask

/-!
# Integer charge without division by large masks
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

def swap (s n j X : ℕ) : ℕ :=
  if j = n then X else
   (((X >>> (s*2^j)) &&& (ones (s*2^n) ^^^ stripes s n j)) |||
    ((X <<< (s*2^j)) &&& stripes s n j)) &&& ones (s*2^n)

theorem swap_eq (hs : 0 < s) (n j X : ℕ) : swap s n j X = perm s n j X := by
  rw [swap,perm,all_eq hs,stripes_eq hs]

def flipSign (s n j k X : ℕ) : ℤ :=
  let Y := swap s n k X
  (Y : ℤ) - 2 * ↑(Y &&& negMask s n j)

theorem flipSign_eq (hs : 0 < s) (n j k X : ℕ) :
    flipSign s n j k X = signedPerm s n j k X := by
  simp only [flipSign,signedPerm,swap_eq hs,negMask_eq hs]

noncomputable def partialSum (s n X : ℕ) (p L : ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => partialSum s n X p L j + (p * flipSign s n j j X +
      L * (flipSign s n (j+1) (j+1) X - flipSign s n j (j+1) X))

theorem partialSum_eq (hs : 0 < s) (n X : ℕ) (p L : ℤ) (j : ℕ) :
    partialSum s n X p L j = rows s n X p L j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [partialSum,rows,ih,flipSign_eq hs]

def actFast (n X : ℕ) (p L : ℤ) : ℤ :=
  partialSum width n X p L n + (p-L) * flipSign width n n n X

theorem actFast_eq (n X : ℕ) (p L : ℤ) :
    actFast n X p L = charge width n X p L := by
  have hs : 0 < width := by decide
  rw [actFast,partialSum_eq hs,flipSign_eq hs,charge]

def adjFast (n r X : ℕ) (p L : ℤ) : ℤ :=
  actFast n X p L - actFast n (broadcast width (2^n) (2^r)) p L

theorem adjFast_eq (n r X : ℕ) (p L : ℤ) :
    adjFast n r X p L = offset n r X p L := by
  rw [adjFast,actFast_eq,actFast_eq,offset]


end
end Theory.KitaevCut.CutBits
