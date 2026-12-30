import InsetStrictGainMatrix

/-!
# Decoding the checks on each quadratic form
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Machine.StrictStorage Finset
open Guard (Rows)

def atCell (n : ℕ) (S : Rows) (i j : ℕ) : ℤ :=
  if i < n ∧ j < n then cell (S i) j else 0

def bottom (d : ℕ) (S L : Rows) (i j : ℕ) : ℤ :=
  cell (S i) j * 2^112 - square d L i j - if i = j then 2^184 else 0

def change (n : ℕ) (D : Data) (i j : ℕ) : ℤ :=
  (cell D.U i * cell D.U j - cell D.out i * cell D.out j - square (n+2) D.factor i j) * 2^112 -
  form n D.A D.start i j + atCell n D.current i j * 2^224 -
  form n D.B D.stop i j - if i = j then 2^287 else 0

variable {n d i j : ℕ} {D : Data} {S : Rows}

theorem pad_eq (hs : Good n n S) (i : ℕ) :
    pad n S i = weigh (n+2) (atCell n S i) := by
  unfold pad
  split <;> rename_i hi
  · rw [strip_eq (hs i hi)]
    unfold weigh
    have h : ∑ j ∈ range n, (StrictStorage.base:ℤ)^j * atCell n S i j =
        ∑ j ∈ range (n+2), (StrictStorage.base:ℤ)^j * atCell n S i j := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      simp only [mem_range] at hj
      simp [atCell,hj]
    rw [← h]
    apply sum_congr rfl
    intro j hj
    simp only [atCell,hi,mem_range.mp hj,and_self,↓reduceIte]
  · simp [weigh,atCell,hi]

theorem at_limit (hs : Good n n S) (i j : ℕ) : |atCell n S i j| ≤ 2^115 := by
  rw [atCell]
  split
  · rename_i hx
    exact cell_limit (hs i hx.1) hx.2
  · norm_num

theorem Certified.initial_eq (h : Certified d n D) (hi : i < d) :
    clearRow d D.current D.clear i = weigh d (bottom d D.current D.clear i) := by
  rw [clearRow,strip_prefix,gram_eq h.clear.1,weigh_mono hi,
    mul_comm _ ((2:ℤ)^112),weigh_mul,weigh_sub,weigh_sub]
  apply congrArg (weigh _)
  funext k
  rw [bottom,mul_comm]

theorem Certified.initial_limit (h : Certified d n D) (hi : i < d) (hj : j < d) :
    |bottom d D.current D.clear i j| ≤ 2^173 := by
  have hd := h.enough
  have hn := h.small
  apply near_limit (k := 173) _ _ hj (by decide) (by decide)
  · rw [← h.initial_eq hi]
    exact h.clear.2 _ hi
  · intro l hl
    have x := abs_le.mp (cell_limit (h.forms.2.2.2.2 i (by omega)) (show l < n by omega))
    have y := abs_le.mp (square_limit (by omega) h.clear.1 hi hl)
    rw [bottom,abs_le]
    split <;> omega

theorem Certified.delta_eq (h : Certified d n D) (hi : i < n+2) :
    delta n D i = weigh (n+2) (change n D i) := by
  have hn : n ≤ 2^13 := by have := h.small; omega
  obtain ⟨ha,hb,hs,ht,hc⟩ := h.forms
  simp only [delta]
  rw [strip_eq h.vectors.1,strip_eq h.vectors.2.1,gram_eq h.factor,
    quadratic_eq hn ha hs hi,quadratic_eq hn hb ht hi,pad_eq hc,weigh_mono hi,
    mul_comm _ ((2:ℤ)^112),mul_comm _ ((2:ℤ)^224),weigh_mul,weigh_mul,weigh_mul,
    weigh_sub,weigh_sub,weigh_mul,weigh_sub,weigh_add,weigh_sub,weigh_sub]
  apply congrArg (weigh _)
  funext k
  unfold change
  ring

theorem pair_limit {a b : ℤ} (ha : |a| ≤ 2^115) (hb : |b| ≤ 2^115) :
    |a*b| ≤ 2^230 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by decide)).trans (by decide)

theorem Certified.change_limit (h : Certified d n D) (hi : i < n+2) (hj : j < n+2) :
    |change n D i j| ≤ 2^274 := by
  have hn := h.small
  apply near_limit (k := 274) _ _ hj (by decide) (by decide)
  · rw [← h.delta_eq hi]
    exact (h.tests hi).2
  intro k hk
  obtain ⟨ha,hb,hs,ht,hc⟩ := h.forms
  have h₀ := abs_le.mp (form_limit (by omega) ha hs hi hk)
  have h₁ := abs_le.mp (form_limit (by omega) hb ht hi hk)
  have h₂ := abs_le.mp (at_limit hc i k)
  have h₃ := abs_le.mp (square_limit (by omega) h.factor hi hk)
  have h₄ := abs_le.mp (pair_limit (cell_limit h.vectors.1 hi) (cell_limit h.vectors.1 hk))
  have h₅ := abs_le.mp (pair_limit (cell_limit h.vectors.2.1 hi) (cell_limit h.vectors.2.1 hk))
  rw [change,abs_le]
  split <;> omega

end Theory.KitaevCut.Inset.Machine.StrictGain
