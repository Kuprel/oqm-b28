import CutBlocksAction

/-!
# Signed inputs and a per-block test for inequalities
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {c : ℕ} {W V U R : Cube c → ℕ}

theorem join_rep (hr : 2*2^r < 2^width) (k c : ℕ) :
    join k c (fun _ => broadcast width (2^k) (2^r)) = fun _ => (2:ℤ)^r := by
  have hr' : 2^r < 2^width := by omega
  funext x
  obtain ⟨i,j,rfl⟩ := link_onto k c x
  rw [join_link,raw,dig_rep (by decide) (index_lt j) hr']
  push_cast;rfl

def corrected (k c r : ℕ) (W : Cube c → ℕ) (p L : ℤ) (i : Cube c) : ℤ :=
  blockCharge k p L c W i - blockCharge k p L c (fun _ => broadcast width (2^k) (2^r)) i

theorem eval_corrected (hw : Bounded k c W) (hr : 2*2^r < 2^width) (p L : ℤ) (i : Cube c) :
    ev width (fun j => mix p L (shifted k c r W) (link k c i j)) = corrected k c r W p L i := by
  have e : shifted k c r W = (fun x => join k c W x -
      join k c (fun _ => broadcast width (2^k) (2^r)) x) := by
    rw [join_rep hr];rfl
  rw [e,mix_sub,corrected]
  rw [ev_sub,eval_block hw,eval_block (bounded_rep hr _ _)]

theorem eval_shifted (hw : Bounded k c W) (r : ℕ) (i : Cube c) :
    ev width (fun j => shifted k c r W (link k c i j)) = (W i:ℤ) - spread k ((2:ℤ)^r) := by
  unfold shifted
  rw [ev_sub,eval_join hw,ev_spread]

theorem ok_at {v : Cube (k+c) → ℤ} (hb : fits v) (f : Cube c → ℤ)
    (he : ∀ i, ev width (fun j => v (link k c i j)) = f i)
    (hc : ∀ i, ok k (f i) = true) : ∀ x, 0 ≤ v x := by
  intro x
  obtain ⟨i,j,rfl⟩ := link_onto k c x
  exact ok_le (hc i) (he i) (fun _ => hb _) j


end
end Theory.KitaevCut.CutBits
