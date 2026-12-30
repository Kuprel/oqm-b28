import InsetStrictGainCore
import InsetStrictStoreSums

/-!
# The packed dot products in the two Gram tests
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Machine.StrictStorage Finset
open Guard (Rows total_eq)

def Good (n m : ℕ) (A : Rows) : Prop := ∀ i < n, size m (A i) = true

variable {m n i j x b : ℕ}

theorem length_ok (h : size n x = true) : x < place n := by
  simp only [size,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem cell_limit (h : size n x = true) (hj : j < n) : |cell x j| ≤ 2^115 := by
  simp only [size,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := congrArg (fun y => lane y j) h.2
  rw [lane_and,lane_constant (by decide) hj,show lane 0 j = 0 by simp [lane]] at ht
  have hh := (StrictStorage.split (k := 116) (by decide) ht).2
  unfold cell
  rw [abs_le]
  omega

theorem near_limit {f : ℕ → ℤ} {k : ℕ} (h : near n (2^k) (weigh n f) = true)
    (hb : ∀ l < n, |f l| ≤ 2^541) (hj : j < n) (hk : 2^k ≤ (2:ℕ)^274)
    (hd : StrictStorage.base-1 = (StrictStorage.base-2^(k+1)) ||| (2^(k+1)-1)) :
    |f j| ≤ (2:ℤ)^k := by
  simp only [near,decide_eq_true_eq] at h
  have ht := congrArg (fun y => lane y j) h
  have he : StrictStorage.base-2*2^k < StrictStorage.base := by
    have := show 0 < StrictStorage.base by decide
    have := show 0 < (2:ℕ)^k by positivity
    omega
  rw [lane_and,lane_constant he hj,lane_constant (by decide) hj,← pow_succ'] at ht
  have hv := StrictStorage.split hd ht
  rw [pow_succ' (2:ℕ) k] at hv
  have hr := take_signed (f := f) (b := 2^542+2^k) (by
    intro u hu
    have h₁ := abs_le.mp (hb u hu)
    unfold StrictStorage.base
    omega) hj
  rw [abs_le,← show (↑((2:ℕ)^k):ℤ) = (2:ℤ)^k by push_cast; rfl]
  omega

theorem strip_eq (h : size n x = true) : strip n x = weigh n (cell x) := by
  rw [strip,signed _ (length_ok h)]
  apply congrArg (weigh _)
  funext k
  simp [cell]

theorem strip_prefix (m x : ℕ) :
    strip m (x % place m) = weigh m (cell x) := by
  have hm := show 0 < place m by rw [place_eq]; unfold StrictStorage.base; positivity
  rw [strip,signed _ (Nat.mod_lt x hm)]
  unfold weigh
  apply sum_congr rfl
  intro k hk
  have h₂ : x % place m = ∑ j ∈ range m, StrictStorage.base^j * lane x j := by
    rw [place_eq,Guard.unpack]
    simp only [lane_eq]
  simp only [h₂,take_digit (fun j _ => lane_lt x j) k (mem_range.mp hk)]
  simp [cell]

theorem combine_eq {A : Rows} (h : Good n m A) (g : ℕ → ℤ) :
    combine n m g A = weigh m (fun j => ∑ k ∈ range n, g k * cell (A k) j) := by
  rw [combine,total_eq]
  have he (k : ℕ) :
      (if g k = 0 then 0 else g k * strip m (A k)) = g k * strip m (A k) := by
    split <;> simp_all
  simp only [he]
  exact weave m n g (fun j k => cell (A k) j) (fun k => strip m (A k))
    (fun k hk => strip_eq (h k hk))

def square (n : ℕ) (L : Rows) (i j : ℕ) : ℤ :=
  ∑ k ∈ range n, cell (L k) i * cell (L k) j

theorem gram_eq {L : Rows} (h : Good n n L) (i : ℕ) :
    gram n L i = weigh n (square n L i) := combine_eq h _

end Theory.KitaevCut.Inset.Machine.StrictGain
