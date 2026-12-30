import LocusEndpoint

/-!
# Gaps between consecutive negative coefficients
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


def Consecutive (n i j : ℕ) : Prop :=
  Marked n i ∧ Marked n j ∧ i < j ∧ ∀ k : ℕ, i < k → k < j → ¬ Marked n k

def Thin (n d : ℕ) : Prop := ∀ i j, Consecutive n i j → d*(j-i) ≤ size n

theorem narrow_iff {d : ℕ} (hn : 0 < n) (hd : 0 < d) (h : Consecutive n i j) :
    d*(j-i) ≤ size n ↔ node (size n) j - node (size n) i ≤ 1/(d:ℝ) := by
  have hv := size_pos hn
  rw [node,node,← sub_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  rw [← Nat.cast_sub h.2.2.1.le]
  exact_mod_cast Iff.rfl

theorem missing (hn : 0 < n) (h : Consecutive n i j) (hx : x ∈ row n)
    (hl : node (size n) i < x) (hr : x < node (size n) j) : False := by
  obtain ⟨k,hk,rfl⟩ := hx
  exact h.2.2.2 k ((node_order hn).lt_iff_lt.mp hl) ((node_order hn).lt_iff_lt.mp hr) hk

theorem cross (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (hb : b < right n)
    (hx : ∀ x ∈ row n, x ∉ Icc a b) :
    ∃ i j : ℕ, Consecutive n i j ∧ node (size n) i < a ∧ b < node (size n) j := by
  classical
  have hex : ∃ j : ℕ, Marked n j ∧ b < node (size n) j :=
    ⟨_,right_marked hn,hb⟩
  let j := Nat.find hex
  have hj : Marked n j ∧ b < node (size n) j := Nat.find_spec hex
  have hj₀ : 0 < j := by
    by_contra! hh
    have h₀ : j = 0 := by omega
    have hg := hj.2
    rw [h₀,node,Nat.cast_zero,zero_div] at hg
    linarith
  let i := Nat.findGreatest (Marked n) (j-1)
  have hi : Marked n i := Nat.findGreatest_spec (Nat.zero_le _) (origin hn)
  have hij : i < j := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  refine ⟨i,j,⟨hi,hj.1,hij,fun k hk hl => Nat.findGreatest_is_greatest hk (by omega)⟩,
    ?_,hj.2⟩
  have hu : node (size n) i ≤ b :=
    le_of_not_gt fun ht => Nat.find_min hex hij ⟨hi,ht⟩
  exact not_le.mp fun hh => hx _ ⟨i,hi,rfl⟩ ⟨hh,hu⟩

theorem full_iff
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Icc 0 (coordinate p) ⊆ zeroSet := by
  have hm := coordinate_mem hp.1.1
  constructor
  · intro h x hx
    have hu : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hm.2⟩
    have hl := physical_decreasing.antitoneOn hu hm hx.2
    rw [of_coordinate hp.1.1] at hl
    exact ⟨hu,h _ ⟨hl,(physical_mem hu).2⟩⟩
  · intro h α hα
    have hu := show α ∈ Icc (0:ℝ) (1/2) from ⟨hp.1.1.1.trans hα.1,hα.2⟩
    have hc := coordinate_mem hu
    have hle : coordinate α ≤ coordinate p := by
      by_contra! hh
      have hw := physical_decreasing hm hc hh
      rw [of_coordinate hu,of_coordinate hp.1.1] at hw
      exact hw.not_ge hα.1
    simpa only [of_coordinate hu] using (h (show coordinate α ∈ Icc 0 (coordinate p)
      from ⟨hc.1,hle⟩)).2

end
end Theory.KitaevCut.Locus
