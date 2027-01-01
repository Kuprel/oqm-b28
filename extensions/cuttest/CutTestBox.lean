import CutTestBounds

/-!
# Scalar, vacuum and box inequalities
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {v w y z : Cube n → ℤ}

def input (n : ℕ) (p h a : ℤ) (X Y Z : ℕ) : Bool :=
  decide (n ≤ 30 ∧ 0 < h ∧ h ≤ p ∧ p+h ≤ den ∧ 0 < a ∧ a ≤ cap) &&
  decide (0 < dig width X 0 ∧ dig width Z 0 = 0) &&
  small width 112 (2^n) X && small width 127 (2^n) Y && small width 112 (2^n) Z

structure Valid (n : ℕ) (p h a : ℤ) (X Y Z : ℕ) : Prop extends Sizes n p h a where
  anchor : 0 < raw width n X (vac n)
  fixed : raw width n Z (vac n) = 0
  fst : small width 112 (2^n) X = true
  snd : small width 127 (2^n) Y = true
  trd : small width 112 (2^n) Z = true

theorem input_true (hg : input n p h a X Y Z = true) : Valid n p h a X Y Z := by
  simp only [input,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨c,d,e,f,g,h⟩,⟨i,j⟩⟩,hx⟩,hy⟩,hz⟩ := hg
  refine ⟨⟨c,d,e,f,g,h⟩,?_,?_,hx,hy,hz⟩
  · rw [raw,index_zero];exact_mod_cast i
  · rw [raw,index_zero,j,Nat.cast_zero]

def box (n : ℕ) (a : ℤ) (X Z : ℕ) : Bool :=
  ok n (↑X - (Z:ℤ)) && ok n (spread n cap - ↑X) &&
    ok n (spread n (a-1) - (n+1:ℤ) * ↑Z)

theorem Valid.bounds (hc : Valid n p h a X Y Z) (hg : box n a X Z = true) :
    (∀ i, 0 ≤ raw width n Z i ∧ raw width n Z i ≤ raw width n X i ∧
      raw width n X i ≤ cap) ∧ (∀ i, (n+1:ℤ)*raw width n Z i < a) := by
  simp only [box,Bool.and_eq_true] at hg
  have hx := (small_true (by decide) hc.fst).1
  have hz := (small_true (by decide) hc.trd).1
  have hxz : ∀ i, 0 ≤ raw width n X i - raw width n Z i := by
    apply ok_le hg.1.1
    · rw [ev_sub,ev_raw hx,ev_raw hz]
    intro i
    have u := raw_bound (by decide) hc.fst i
    have v := raw_bound (by decide) hc.trd i
    dsimp only;rw [abs_le];omega
  have hx' : ∀ i, 0 ≤ cap - raw width n X i := by
    apply ok_le hg.1.2
    · rw [ev_sub,ev_spread,ev_raw hx]
    intro i
    have u := raw_bound (by decide) hc.fst i
    dsimp only;rw [abs_le];unfold cap;omega
  constructor
  · exact fun i => ⟨(raw_bound (by decide) hc.trd i).1,sub_nonneg.mp (hxz i),sub_nonneg.mp (hx' i)⟩
  · have hv : ∀ i, 0 ≤ (a-1) - (n+1:ℤ)*raw width n Z i := by
      apply ok_le hg.2
      · rw [ev_sub,ev_spread,ev_mul,ev_raw hz]
      intro i
      have u := raw_bound (by decide) hc.trd i
      have hb : (n+1:ℤ)*raw width n Z i ≤ 31*(2*2^112) :=
        mul_le_mul (by have := hc.count;omega) u.2.le u.1 (by norm_num)
      have he := mul_nonneg (by positivity : (0:ℤ) ≤ n+1) u.1
      have := hc.margin
      have H := hc.max
      unfold cap at H
      dsimp only;rw [abs_le];omega
    intro i
    have := hv i
    omega


end
end Theory.KitaevCut.CutBits
