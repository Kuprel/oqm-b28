import LaneCompare

/-!
# Checking both endpoints in both orders using entire packed rows
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def endpoints (Y : Cube n → ℕ) (i : Cube n) (a b : ℕ) : Bool :=
  compareRows n (product 1 0 n (pulse n) i) (product a 1000 n Y i)
    (turn n 0 (product b 1000 n Y) i)

def networkRow (Y : Cube n → ℕ) (i : Cube n) : Bool :=
  small n (Y i) && endpoints Y i 98 98 && endpoints Y i 98 174 &&
    endpoints Y i 174 98 && endpoints Y i 174 174

def network (Y : Cube n → ℕ) := allRows n (networkRow Y)

theorem pair_sound {a b : ℕ} (ha : a ≤ 174) (hb : b ≤ 174)
    (hn : n ≤ 127) {Y : Cube n → ℕ} (hy : Compact Y) {i : Cube n}
    (h : endpoints Y i a b = true) (j : Cube n) :
    applyInt a 1000 n (column (decode Y) j) i + applyInt b 1000 n (column (decode Y) i) j <
      10000000000000 * applyInt 1 0 n (basis j) i := by
  have H : narrow n (turn n 0 (product b 1000 n Y) i) := by
    intro p
    rw [centered,turn_digit]
    exact end_narrow hb hn hy p i
  have g := compare_sound (pulse_narrow hn i) (end_narrow ha hn hy i) H h j
  have hn' : n ≤ 255 := by omega
  unfold centered at g
  rwa [turn_digit,endpoint_entry ha hn' hy,endpoint_entry hb hn' hy,direction_entry hn',
    add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left] at g

theorem network_cert (hn : n ≤ 127) {Y : Cube n → ℕ} (h : network Y = true) :
    Cert (98/1000) (174/1000) (witness (decode Y)) := by
  rw [network,rows_iff] at h
  simp only [networkRow,Bool.and_eq_true] at h
  have hy : Compact Y := by
    refine ⟨fun i => ?_,fun i j => (small_entry (h i).1.1.1.1 j).2⟩
    exact (small_entry (h i).1.1.1.1 i).1
  apply valid_cert 98 174
  intro i j
  obtain ⟨⟨⟨⟨_,ll⟩,lr⟩,rl⟩,rr⟩ := h i
  rw [valid,decide_eq_true_eq,raw,raw,max_add,add_max,add_max,
    max_lt_iff,max_lt_iff,max_lt_iff]
  exact ⟨⟨pair_sound (by decide) (by decide) hn hy ll j,
    pair_sound (by decide) (by decide) hn hy lr j⟩,
    ⟨pair_sound (by decide) (by decide) hn hy rl j,
    pair_sound (by decide) (by decide) hn hy rr j⟩⟩

theorem network_strict (hn : n ≤ 127) {Y : Cube n → ℕ} (h : network Y = true) :
    StrictMonoOn (fun x => x * signal x n) (Icc (98/1000) (174/1000)) :=
  ConeTest.strict (by norm_num) (network_cert hn h)

end
end Theory.KitaevCut.Lane
