import TailNegativeMean
import TailNegativeCert

/-!
# An interval for the unrestricted average from a finite tree of samples
-/

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits Prefix
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}
open ReflectCut CutDot RiseBits
variable {W Z : Cube c → ℕ} {s b : ℤ} {A B H J : Box}

structure Tree (k c : ℕ) (W : Cube c → ℕ) (i : ℕ) (B : Box) (s : ℤ) (H : Box) : Prop where
  head : sample k c W 0 = s
  eval : ∀ {t : ℝ}, Holds B (den*t) → k+c ≤ 25 → fit k c W →
    ∀ {Z : Cube c → ℕ}, fits k c Z = true →
    ∀ {v : Cube (k+c) → ℝ}, (∀ x, |(v - PackedCut.vec (join k c W)) x| ≤
      PackedCut.vec (join k c Z) x) → Holds H (den * mean t v i / 2^204)

theorem head_bound (hs : sample k c W 0 = s) (hn : k+c ≤ 25) (hw : fit k c W)
    (hz : fits k c Z = true) {v : Cube (k+c) → ℝ}
    (hv : ∀ x, |(v - PackedCut.vec (join k c W)) x| ≤ PackedCut.vec (join k c Z) x) :
    Holds (pad s) (BondMoment.slope v 0 / 2^204) := by
  subst s
  exact padding (RiseBits.close hn hw hz hv (Nat.zero_le _))

theorem leaf (B : Box) (hs : sample k c W 0 = s) :
    Tree k c W 0 B s (times B (pad s)) := by
  refine ⟨hs,?_⟩
  intro t ht hn hw Z hz v hv
  rw [start]
  exact factor ht (head_bound hs hn hw hz hv)

theorem node {W : Cube (c+1) → ℕ} {l : ℤ}
    (hs : sample k (c+1) W 0 = s)
    (hl : Tree k c (W ∘ Sum.inl) i B l H)
    (hr : Tree k c (W ∘ Sum.inr) i B b J) :
    Tree k (c+1) W (i+1) B s (delta B s b H J) := by
  refine ⟨hs,?_⟩
  intro t ht hn hw Z hz v hv
  have hf := head_bound hs hn hw hz hv
  rw [RiseBits.fits,Bool.and_eq_true] at hz
  have hn' : k+c ≤ 25 := by omega
  have hw0 : fit k c (W ∘ Sum.inl) := fun x => hw (Sum.inl x)
  have hw1 : fit k c (W ∘ Sum.inr) := fun x => hw (Sum.inr x)
  have hv0 (x : Cube (k+c)) : |(lo v - PackedCut.vec (join k c (W ∘ Sum.inl))) x| ≤
      PackedCut.vec (join k c (Z ∘ Sum.inl)) x := hv (Sum.inl x)
  have hv1 (x : Cube (k+c)) : |(hi v - PackedCut.vec (join k c (W ∘ Sum.inr))) x| ≤
      PackedCut.vec (join k c (Z ∘ Sum.inr)) x := hv (Sum.inr x)
  exact branch (n := k+c) (u := v) ht hf (head_bound hr.head hn' hw1 hz.2 hv1)
    (hl.eval ht hn' hw0 hz.1 hv0) (hr.eval ht hn' hw1 hz.2 hv1)

structure Positive (n i : ℕ) : Prop where
  prop : ∀ t : ℝ, 0 < t → (D t n).det = 0 → ∀ u, Good (D t n) u 0 → 0 < mean t u i

theorem good {y : Cube (k+c) → ℤ} (hn : k+c ≤ 25) (hw : fit k c W)
    (hc : Cert p h a (join k c W) y (join k c Z)) (hz : fits k c Z = true)
    (hp : Tree k c W i (p-h,p+h) s H) (hl : 0 < H.1) :
    Positive (k+c) i := by
  constructor
  intro q ht hr u hu
  obtain ⟨r,_,he⟩ := hc.check.uniform.test.band ht hr hu
  have g := (hp.eval (enclosure hc ht hr hu).1 hn hw hz he).1
  have hg : 0 < (den:ℝ)*mean q (r • u) i / 2^204 :=
    lt_of_lt_of_le (show (0:ℝ) < H.1 by exact_mod_cast hl) g
  by_contra! hh
  have h : mean q (r • u) i = r^2 * mean q u i := by
    rw [mean,mean,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [h] at hg
  exact (not_le_of_gt hg) (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num [den])
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh)) (by norm_num))

theorem good_grid {V R : Cube c → ℕ} (hn : k+c ≤ 25)
    (hf : scalarTest k c p h a W Z = true)
    (hg : ∀ i, blockTest k c p h a W V Z R i = true) (hz : fits k c Z = true)
    (hp : Tree k c W i (p-h,p+h) s H) (hl : 0 < H.1) :
    Positive (k+c) i := by
  have cert := blocks hf hg
  simp only [blockTest,Bool.and_eq_true] at hg
  have g := grid_of_inputs hf (fun i => (hg i).1.1.1.1.1.1)
  exact good hn g.fst cert hz hp hl

end
end Theory.KitaevCut.TailNegative
