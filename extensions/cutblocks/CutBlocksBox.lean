import CutBlocksInput

/-!
# The box and endpoint inequalities for complete vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {c : ℕ} {W V U R : Cube c → ℕ}

def roomTest (k c : ℕ) (a : ℤ) (X Z : ℕ) : Bool :=
  ok k (↑X - (Z:ℤ)) && ok k (spread k cap - ↑X) &&
    ok k (spread k (a-1) - ((k+c:ℕ)+1:ℤ) * ↑Z)

theorem Grid.bounds (hc : Grid k c p h a W V U R)
    (hg : ∀ i, roomTest k c a (W i) (U i) = true) :
    (∀ x, 0 ≤ join k c U x ∧ join k c U x ≤ join k c W x ∧ join k c W x ≤ cap) ∧
    (∀ x, ((k+c:ℕ)+1:ℤ)*join k c U x < a) := by
  simp only [roomTest,Bool.and_eq_true] at hg
  have hw := blocks_bounded (by decide) hc.fst
  have hu := blocks_bounded (by decide) hc.trd
  have hxz : ∀ x, 0 ≤ join k c W x - join k c U x := by
    refine ok_at ?_ _ ?_ (fun i => (hg i).1.1)
    · intro x
      have u := join_bound hc.fst x
      have v := join_bound hc.trd x
      dsimp only;rw [abs_le];omega
    · intro i;rw [ev_sub,eval_join hw,eval_join hu]
  have hx : ∀ x, 0 ≤ cap - join k c W x := by
    refine ok_at ?_ _ ?_ (fun i => (hg i).1.2)
    · intro x
      have u := join_bound hc.fst x
      dsimp only;rw [abs_le];unfold cap;omega
    · intro i;rw [ev_sub,ev_spread,eval_join hw]
  constructor
  · exact fun x => ⟨(join_bound hc.trd x).1,sub_nonneg.mp (hxz x),sub_nonneg.mp (hx x)⟩
  · have hv : ∀ x, 0 ≤ (a-1) - ((k+c:ℕ)+1:ℤ)*join k c U x := by
      refine ok_at ?_ _ ?_ (fun i => (hg i).2)
      · intro x
        have u := join_bound hc.trd x
        have hb : ((k+c:ℕ)+1:ℤ)*join k c U x ≤ 31*(2*2^112) :=
          mul_le_mul (by have := hc.count;omega) u.2.le u.1 (by norm_num)
        have he := mul_nonneg (by positivity : (0:ℤ) ≤ (k+c:ℕ)+1) u.1
        have := hc.margin
        have H := hc.max
        unfold cap at H
        dsimp only;rw [abs_le];omega
      · intro i;rw [ev_sub,ev_spread,ev_mul,eval_join hu]
    intro x
    have := hv x
    omega

def endpoint (k c : ℕ) (a b : ℤ) (W V : Cube c → ℕ) (i : Cube c) : Bool :=
  ok k ((blockCharge k 1 0 c W i + corrected k c 127 V b 1 i) - spread k a)

theorem Grid.slope_ok (hc : Grid k c p h a W V U R) (hb : |b| ≤ den)
    (hg : ∀ i, endpoint k c a b W V i = true) :
    ∀ x, a ≤ mix 1 0 (join k c W) x + mix b 1 (shifted k c 127 V) x := by
  have hw := blocks_bounded (by decide) hc.fst
  have hv := blocks_bounded (by decide) hc.snd
  have f : ∀ x, 0 ≤ (mix 1 0 (join k c W) x + mix b 1 (shifted k c 127 V) x) - a := by
    unfold endpoint at hg
    refine ok_at ?_ _ ?_ hg
    · intro x
      have u := abs_le.mp (mix_bound hc.count (p := 1) (L := 0) (by decide) (by decide)
        (join_tiny hc.fst) x)
      have v := abs_le.mp (mix_bound hc.count hb (L := 1) (by decide)
        (shifted_bound (by decide) hc.snd) x)
      have := hc.margin
      have H := hc.max
      unfold cap at H
      dsimp only;rw [abs_le];omega
    · intro i;rw [ev_sub,ev_add,eval_block hw,eval_corrected hv (by decide),ev_spread]
  exact fun i => sub_nonneg.mp (f i)


end
end Theory.KitaevCut.CutBits
