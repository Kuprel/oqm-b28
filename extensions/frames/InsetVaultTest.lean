import InsetVaultMatrix

/-!
# A checked integer product for the dissipation inequality

The first product is shared by every column of the second product.
The intermediate matrix is checked entry by entry.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevCut.Inset.Machine.Vault
open Guard Shell Ends Matrix KitaevCheck
noncomputable section

structure Work where
  storage : Rect
  image : Rect
  value : Rect
  first : Rect
  second : Rect

namespace Work
variable (w : Work) (n : ℕ) (s : Side) (Z : Rect) (u : ℕ)

def middle := cmp n (2*n+1) (mm n (fun i j => Z i j - w.storage i j) (port n s)) w.image

def final := cmp (2*n+1) (2*n+1)
  (fun i j => mm n (fun x y => port n s y x) w.image i j +
    children n w.storage i j * (s.unit*s.unit:ℕ)) w.value

def fst := tests n w.storage w.first u n

def snd := tests (2*n+1) w.value w.second (s.unit * (u*s.unit)) (2*n+1)

def F : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (w.storage i j : ℝ)/u

theorem entry : Reads (ord n) (ord n) (w.F n u) w.storage u := fun _ _ => rfl

variable {w n s Z u}

theorem verify {A : Matrix (Fin n) (Fin n) ℝ}
    (hu : 0 < u) (hs : 0 < s.unit) (rn : n ≤ 4095)
    (h : Reads (ord n) (ord n) A Z u)
    (hm : w.middle n s Z) (ht : w.final n s)
    (hf : w.fst n u) (hq : w.snd n s u) :
    Stores ((s.basis n).side false) A := by
  have r := root n s hs
  have f := w.entry n u
  have g := r.tr.mul (((h.minus f).mul r).change hm)
  have d := (child n (s.basis n) f).expand (Nat.mul_pos hs hs)
  rw [show u * (s.unit * s.unit) = s.unit * (u*s.unit) by ring] at d
  have z := (g.plus d).change ht
  refine ⟨w.F n u,psd hu (by simp; omega) f hf,?_⟩
  change (Ends.test (s.basis n).ports A (w.F n u)).PosSemidef
  rw [Ends.test,pull,Matrix.mul_assoc,add_assoc]
  apply psd (by positivity : 0 < s.unit * (u * s.unit)) _ z hq
  simp [Ends.Basis.Extra]
  omega

end Work

def scale : ℕ := 2^80 * 1000000

def unitRaw (s : Side) (t : ℕ) (i j : ℕ) : ℤ :=
  if i = s.vacuum ∧ j = s.vacuum then (t:ℤ)*2^80 else 0

def weight (s : Side) (i j : ℕ) : ℤ := s.weight i j * 1000000

theorem unit (n : ℕ) (s : Side) (t : ℕ) :
    Reads (ord n) (ord n) (((t:ℝ)/1000000) • unitForm (s.basis n).read)
      (unitRaw s t) scale := by
  intro i j
  by_cases hi : i.val=s.vacuum <;> by_cases hj : j.val=s.vacuum <;>
    simp [unitForm,pull,Matrix.mul_apply,Side.basis,ord,unitRaw,scale,hi,hj]; ring

theorem bound (n : ℕ) (s : Side) :
    Reads (ord n) (ord n) (s.weighted n) (weight s) scale := by
  intro i j
  simp only [Side.weighted,of_apply,ord,weight,Int.cast_mul,scale]
  norm_num
  ring

def low (s : Side) (t : ℕ) (i j : ℕ) := weight s i j - unitRaw s t i j
def high (s : Side) (t : ℕ) (i j : ℕ) := unitRaw s t i j - weight s i j

def OK (s : Side) (w : Work) (Z : Rect) :=
  0 < s.unit ∧ w.middle 38 s Z ∧ w.final 38 s ∧ w.fst 38 scale ∧ w.snd 38 s scale

variable {s : Side} {w : Work} {t : ℕ}

theorem below (h : OK s w (low s t)) :
    Stores ((s.basis 38).side false)
      (s.weighted 38 - ((t:ℝ)/1000000) • unitForm (s.basis 38).read) :=
  Work.verify (by decide : 0 < scale) h.1 (by decide : 38 ≤ 4095)
    ((bound 38 s).minus (unit 38 s t)) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem above (h : OK s w (high s t)) :
    Stores ((s.basis 38).side false)
      (((t:ℝ)/1000000) • unitForm (s.basis 38).read - s.weighted 38) :=
  Work.verify (by decide : 0 < scale) h.1 (by decide : 38 ≤ 4095)
    ((unit 38 s t).minus (bound 38 s)) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end
end Theory.KitaevCut.Inset.Machine.Vault
