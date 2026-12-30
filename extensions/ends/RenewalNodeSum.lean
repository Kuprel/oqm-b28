import RenewalEncoding

/-!
# Cutoffs in the middle word and the weighted norm
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Finset Galerkin
noncomputable section

def words : ℕ → Finset Word
  | 0 => ∅
  | n+1 => insert [] ((words n).image (List.cons false) ∪
      (words n).image (List.cons true))

theorem mem_words {n : ℕ} {w : Word} : w ∈ words n ↔ w.length < n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    rcases w with _ | ⟨_ | _,w⟩ <;> simp [words,ih]

theorem node_sum (n : ℕ) (h : Series) :
    nodes n h = ∑ w ∈ words n, h w := by
  induction n generalizing h with
  | zero => simp [nodes,words]
  | succ n ih =>
    have hd : Disjoint ((words n).image (List.cons false)) ((words n).image (List.cons true)) := by
      rw [disjoint_left]
      simp
    have h0 (i : Bool) : Set.InjOn (List.cons i) (words n : Set Word) :=
      fun _ _ _ _ h => (List.cons_eq_cons.mp h).2
    rw [nodes,words,sum_insert (by simp),sum_union hd,sum_image (h0 false),sum_image (h0 true),
      ih,ih,_root_.add_assoc]

variable {n : ℕ} {r : ℝ} {h : Series}

theorem Stops.total (hh : Stops n h) : nodes n h = ∑' w, h w := by
  rw [node_sum,tsum_eq_sum (s := words n)]
  intro w hw
  exact hh _ (not_lt.mp (mt mem_words.mpr hw))

theorem energy (hh : Short n h) :
    nodes (depth n) (fun w => coord r h w ^ 2) = amp r h ^ 2 := by
  have h0 : Stops (depth n) (fun w => coord r h w ^ 2) := by
    intro w hw
    simp [coord, hh w hw]
  rw [h0.total,← pair_self (hh.weighted r)]
  simp only [pair,sq]

theorem too_long (p q : Series) (w v : Word) (hl : v.length < w.length) :
    (p ⋆ᵣ letter w ⋆ᵣ q) v = 0 := by
  induction v generalizing w p with
  | nil =>
    cases w with
    | nil => simp at hl
    | cons => simp [letter]
  | cons i v ih =>
    rw [mul,ih _ _ (by simp at hl; omega),_root_.add_zero]
    rcases w with _|⟨j,w⟩
    · simp at hl
    rw [letter,put_mul]
    by_cases hij : i = j
    · have h1 := ih empty w (by simpa using hl)
      rw [empty_mul] at h1
      simp [put,hij,h1]
    · simp [put,hij]

theorem finite_split {I J : Type} (p : I → Series) (q : J → Series) (h : Series) (n : ℕ) :
    shortState n (split (along n h) p q) := by
  intro w hw
  ext i j
  change nodes n (h * (p i ⋆ᵣ letter w ⋆ᵣ q j)) = 0
  rw [node_sum]
  apply sum_eq_zero
  intro v hv
  rw [Pi.mul_apply,too_long _ _ _ _ ((mem_words.mp hv).trans_le hw)]
  simp

end
end Theory.KitaevCut.Renewal.Ends
