import CutShiftCharge

/-!
# Blocks indexed by an initial string of bits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {c : ℕ} {W V U R : Cube c → ℕ}

noncomputable def link (k : ℕ) : ∀ c, Cube c → Cube k → Cube (k+c)
  | 0, _ => id
  | c+1, x => Sum.elim (fun i => Sum.inl ∘ link k c i) (fun i => Sum.inr ∘ link k c i) x

theorem link_vac (k c : ℕ) : link k c (vac c) (vac k) = vac (k+c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change Sum.inl (link k c (vac c) (vac k)) = Sum.inl (β := Cube (k+c)) (vac (k+c))
    rw [ih]

theorem link_onto (k c : ℕ) (x : Cube (k+c)) :
    ∃ i j, link k c i j = x := by
  induction c with
  | zero => exact ⟨(),x,rfl⟩
  | succ c ih =>
    change Cube (k+c) ⊕ Cube (k+c) at x
    cases x with
    | inl x =>
      obtain ⟨i,j,rfl⟩ := ih x
      exact ⟨Sum.inl i,j,rfl⟩
    | inr x =>
      obtain ⟨i,j,rfl⟩ := ih x
      exact ⟨Sum.inr i,j,rfl⟩

noncomputable def join (k : ℕ) : ∀ c, (Cube c → ℕ) → Cube (k+c) → ℤ
  | 0, W => raw width k (W ())
  | c+1, W => Sum.elim (join k c (W ∘ Sum.inl)) (join k c (W ∘ Sum.inr))

theorem join_link (k c : ℕ) (W : Cube c → ℕ) (i : Cube c) (j : Cube k) :
    join k c W (link k c i j) = raw width k (W i) j := by
  induction c with
  | zero => cases i;rfl
  | succ c ih =>
    cases i with
    | inl i => exact ih (W ∘ Sum.inl) i
    | inr i => exact ih (W ∘ Sum.inr) i

def shifted (k c r : ℕ) (W : Cube c → ℕ) (x : Cube (k+c)) :=
  join k c W x - (2:ℤ)^r

theorem shifted_link (k c r : ℕ) (W : Cube c → ℕ) (i : Cube c) (j : Cube k) :
    shifted k c r W (link k c i j) = bias r k (W i) j := by
  rw [shifted,join_link];rfl

def Bounded (k c : ℕ) (W : Cube c → ℕ) : Prop :=
  ∀ i, W i < 2^(width*2^k)

theorem eval_join (hw : Bounded k c W) (i : Cube c) :
    ev width (fun j => join k c W (link k c i j)) = W i := by
  simp only [join_link,ev_raw (hw i)]

theorem bounded_rep (hr : 2*2^r < 2^width) (k c : ℕ) :
    Bounded k c (fun _ => broadcast width (2^k) (2^r)) := by
  intro i
  rw [broadcast_eq (by decide)]
  exact pk_lt (fun _ _ => by omega)


end
end Theory.KitaevCut.CutBits
