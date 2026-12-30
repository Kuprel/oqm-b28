import RenewalSymbols

/-!
# Truncations converge in the weighted norm

Use the squared tail of the convergent scalar series as a bound for
the difference. This gives a direct approximation by finite inputs
for the form and parity identities.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Galerkin Finset Filter Topology
noncomputable section

structure NormLimit (r : ℝ) (U : ℕ → Series) (u : Series) : Prop where
  limit : Weighted r u
  each : ∀ j, Weighted r (U j)
  error : ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ j, AtMost r (b j) (U j-u)

def cut (u : Series) (j : ℕ) := headSum u (range j)

theorem cut_word (u : Series) (j : ℕ) (w : Word) :
    cut u j w = if w.length < j then u w else 0 := by
  simp [cut,headSum_apply]

theorem cut_short (u : Series) (j : ℕ) : Short j (cut u j) := by
  intro w hw
  have hj : j ≤ depth j := by unfold depth; nlinarith
  rw [cut_word, ite_eq_right (not_lt.mpr (hj.trans hw))]

theorem cut_grade {u : Series} (hu : grade u = -u) (j : ℕ) :
    grade (cut u j) = -cut u j := by
  funext w
  have hh := congrFun hu w
  simp only [grade,Pi.neg_apply,cut_word] at hh ⊢
  split <;> simp [hh]

variable {r : ℝ} {U V : ℕ → Series} {u v : Series} {F : Series → Series}

theorem cut_tail (u : Series) (j n : ℕ) :
    size n (cut u j - u) = if j ≤ n then size n u else 0 := by
  by_cases hn : j ≤ n
  · have hh : layer n (cut u j-u) = layer n (-u) := by
      funext i
      simp [layer,cut_word,not_lt.mpr hn]
    rw [ite_eq_left hn,← size_neg n u]
    simp only [size,mass,hh]
  · simp [size,mass,layer,cut_word,lt_of_not_ge hn,hn]

theorem cut_limit (hu : Weighted r u) : NormLimit r (cut u) u := by
  let a (n : ℕ) := (r^n*size n u)^2
  let b (j : ℕ) := (∑' n, a n) - ∑ n ∈ range j, a n
  have ha : Summable a := hu
  have hn (n : ℕ) : 0 ≤ a n := sq_nonneg _
  have hb (j : ℕ) : 0 ≤ b j := sub_nonneg.mpr
    (ha.sum_le_tsum (range j) (fun i _ => hn i))
  have ht : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (ha.hasSum.tendsto_sum_nat.const_sub (∑' n, a n))
  refine ⟨hu,fun j => (cut_short u j).weighted _,fun j => Real.sqrt (b j),
    by simpa using ht.sqrt,fun j => ⟨Real.sqrt_nonneg _,fun S => ?_⟩⟩
  rw [Real.sq_sqrt (hb j)]
  let T := S.filter (fun n => j ≤ n)
  have hd : Disjoint T (range j) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact not_lt.mpr (mem_filter.mp hi).2 (mem_range.mp hi')
  have hs := ha.sum_le_tsum (T ∪ range j) (fun i _ => hn i)
  rw [sum_union hd] at hs
  apply le_trans _ (le_sub_iff_add_le.mpr hs)
  unfold T
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  rw [cut_tail]
  split <;> simp [a]

theorem NormLimit.map (h : NormLimit r U u) (hr : 1 < r) (hf : Regular r F) :
    NormLimit r (fun j => F (U j)) (F u) := by
  obtain ⟨D,hd⟩ := hf.moment hr
  obtain ⟨c,hc,he⟩ := h.error
  refine ⟨hf.stay hr h.limit,fun j => hf.stay hr (h.each j),fun j => D*c j,
    by simpa using hc.const_mul D,fun j => ?_⟩
  rw [← LinearOn.sub hf.linear (h.each j) h.limit]
  exact hd.bound (by linarith) (he j)

end
end Theory.KitaevCut.Renewal.Transfer
