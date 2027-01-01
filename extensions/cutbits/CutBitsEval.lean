import CutBitsSum

/-!
# A bounded radix expansion detects all coordinates
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

def ev (s : ℕ) (v : Cube n → ℤ) : ℤ :=
  ∑ x, ((2:ℤ)^s)^(index n x) * v x

def coord (n i : ℕ) : Cube n :=
  if h : i < 2^n then (index_onto h).choose else vac n

theorem coord_index (x : Cube n) : coord n (index n x) = x := by
  rw [coord,dite_eq_left (index_lt x)]
  exact index_injective n (index_onto (index_lt x)).choose_spec

theorem index_coord (hi : i < 2^n) : index n (coord n i) = i := by
  obtain ⟨x,rfl⟩ := index_onto hi
  rw [coord_index]

variable (v w : Cube n → ℤ)

theorem ev_sum (s : ℕ) : ev s v =
    ∑ i ∈ range (2^n), ((2:ℤ)^s)^i * v (coord n i) := by
  refine sum_bij (fun x _ => index n x) (fun x _ => mem_range.mpr (index_lt x))
    (fun _ _ _ _ h => index_injective n h) ?_ ?_
  · intro i hi
    exact ⟨coord n i,mem_univ _,index_coord (mem_range.mp hi)⟩
  · intro x _;rw [coord_index]

theorem ev_add (s : ℕ) : ev s (fun x => v x + w x) = ev s v + ev s w := by
  simp only [ev,mul_add,Finset.sum_add_distrib]

theorem ev_sub (s : ℕ) : ev s (fun x => v x - w x) = ev s v - ev s w := by
  simp only [ev,mul_sub,Finset.sum_sub_distrib]

theorem ev_mul (s : ℕ) (p : ℤ) : ev s (fun x => p * v x) = p * ev s v := by
  simp only [ev,Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring

theorem ev_eq {v w : Cube n → ℤ} (h : ev s v = ev s w)
    (hb : ∀ x, |v x - w x| < (2:ℤ)^s) : v = w := by
  have e : ev s (fun x => v x - w x) = 0 := by rw [ev_sub,h,sub_self]
  rw [ev_sum] at e
  have a := residual_zero (B := (2:ℤ)^s) (by positivity) (2^n)
    (fun i => v (coord n i) - w (coord n i)) (fun _ _ => hb _) e
  funext x
  have g := a _ (index_lt x)
  rw [coord_index] at g
  exact sub_eq_zero.mp g

def raw (s n X : ℕ) (x : Cube n) : ℤ := dig s X (index n x)

theorem ev_raw (hx : X < 2^(s*2^n)) : ev s (raw s n X) = X := by
  rw [ev_sum]
  conv_rhs => rw [← unpack (s := s) X (2^n) hx]
  unfold pk
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [raw,index_coord (mem_range.mp hi),pow_mul,mul_comm]

theorem ev_const (hs : 0 < s) (n : ℕ) (hx : X < 2^s) :
    ev s (fun _ : Cube n => (X:ℤ)) = broadcast s (2^n) X := by
  have h := ev_raw (s := s) (n := n) (X := broadcast s (2^n) X)
    (by rw [broadcast_eq hs];exact pk_lt (fun _ _ => hx))
  have g : raw s n (broadcast s (2^n) X) = fun _ => (X : ℤ) := by
    funext x;rw [raw,dig_rep hs (index_lt x) hx]
  rw [g] at h
  exact h


end
end Theory.KitaevCut.CutBits
