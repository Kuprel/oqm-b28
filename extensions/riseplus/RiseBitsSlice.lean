import RiseBitsRadius

/-!
# Bounding signed products one group at a time
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

namespace Theory.KitaevCut.RiseBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits CutDot
noncomputable section

variable {n j k i s r m l c : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

def near (x v r : ℤ) : Prop :=
  (v-r) * 2^184 ≤ x ∧ x ≤ (v+r) * 2^184

def neat (x v : ℤ) : Bool := decide ((x / 2^184 - v).natAbs ≤ 30)

theorem leaf {x v : ℤ} (h : neat x v = true) : near x v 32 := by
  simp only [neat,decide_eq_true_eq] at h
  unfold near
  norm_num at *
  omega

theorem near_sub {x y v w r s : ℤ} (h : near x v r) (g : near y w s) :
    near (x-y) (v-w) (r+s) := by
  unfold near at *
  constructor <;> linarith

theorem near_add {x y v w r s : ℤ} (h : near x v r) (g : near y w s) :
    near (x+y) (v+w) (r+s) := by
  unfold near at *
  constructor <;> linarith

theorem near_twice {x v r : ℤ} (h : near x v r) :
    near (2*x) (2*v) (2*r) := by
  unfold near at *
  constructor <;> linarith

variable {A B : Cube (c+1) → ℕ} {v w r u : ℤ}

theorem partial_sum
    (h : near (blockDot k c (A ∘ Sum.inl) (B ∘ Sum.inl)) v r)
    (l : near (blockDot k c (A ∘ Sum.inr) (B ∘ Sum.inr)) w u) :
    near (blockDot k (c+1) A B) (v+w) (r+u) := by
  rw [blockDot]
  exact near_add h l

theorem partial_zero
    (h : near (blockDot k c (A ∘ Sum.inl) (A ∘ Sum.inr)) v r) :
    near (total k (c+1) A 0) (2*v) (2*r) := by
  rw [total]
  exact near_twice h

theorem partial_step
    (h : near (total k c (A ∘ Sum.inl) i) v r)
    (l : near (total k c (A ∘ Sum.inr) i) w u) :
    near (total k (c+1) A (i+1)) (v-w) (r+u) := by
  rw [total]
  exact near_sub h l

theorem near_exact {W : Cube c → ℕ}
    (h : near (total k c W j) v r)
    (lo : p * 2^20 ≤ v-r) (hi : v+r < (p+1) * 2^20) :
    sample k c W j = p := by
  unfold near at h
  unfold sample
  norm_num at *
  omega

theorem part_size
    (h : fits k c (A ∘ Sum.inl) = true)
    (l : fits k c (A ∘ Sum.inr) = true) : fits k (c+1) A = true := by
  rw [fits,h,l]
  rfl

end
end Theory.KitaevCut.RiseBits
