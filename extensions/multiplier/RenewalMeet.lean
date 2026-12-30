import RenewalCrossStep

/-!
# The two orders of a split

A prefix and a suffix can leave an ordinary middle or overlap in the
opposite order. In the second case the empty overlap has already been
counted by the first term and is subtracted once.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Transfer Galerkin
noncomputable section

variable {n m : ℕ} {p q f g : Series}

def strict (p q : Series) := pair 1 p q - p [] * q []

theorem strict_add {x y z : Series} (hx : Fast x) (hy : Fast y) (hz : Fast z) :
    strict (x+y) z = strict x z + strict y z := by
  rw [strict,strict,strict,pair_left_add hx hy hz,Pi.add_apply]
  ring

theorem strict_scale (a : ℝ) (x y : Series) :
    strict (a • x) y = a * strict x y := by
  rw [strict,strict,scale_pair,Pi.smul_apply,smul_eq_mul]
  ring

theorem strict_before (n : ℕ) (g : Series) (hp : Fast p) (hq : Fast q) :
    strict (before (n+1) g p) q = g [] * strict p q +
      strict (before n (tailAt false g) (tailAt false p)) q +
      strict (before n (tailAt true g) (tailAt true p)) q := by
  have h0 (i : Bool) := fast_before (hp.tail i) n (tailAt i g)
  rw [before_step,strict_add ((hp.scaled _).add (h0 false)) (h0 true) hq,
    strict_add (hp.scaled _) (h0 false) hq,strict_scale]

theorem strict_after (hf : Stops m f) (hp : Fast p) (hq : Fast q) :
    strict p (after m f q) = pair 1 (p ⋆ᵣ f) q - p [] * pair 1 f q := by
  rw [strict,after_value,along_one hf,pair_after hf hp hq]
  rfl

theorem meet (hp : Fast p) (hq : Fast q) (hf : Stops m f) (hg : Stops n g) :
    pair 1 (p ⋆ᵣ f) (g ⋆ᵣ q) =
      pair 1 (peel false p g) (peel true (reflected q) f) +
      strict (before n g p) (after m f q) := by
  induction n generalizing g p with
  | zero =>
    have hz : peel false p g = 0 := funext (fun w => hg.peeling false p w (Nat.zero_le _))
    have he : before 0 g p = 0 := by funext w; rfl
    have h0 : g = 0 := funext (fun w => hg w (Nat.zero_le _))
    rw [hz,he,h0,Renewal.zero_mul,strict]
    simp [pair,coord]
  | succ n ih =>
    have ht (i : Bool) : Stops n (tailAt i g) := hg.bit false i
    rw [cross_step hp hq hf.fast hg.fast,ih (hp.tail false) (ht false),
      ih (hp.tail true) (ht true),pair_reduce hg,
      strict_before _ _ hp (fast_after hq m f),strict_after hf hp hq,pair_peel hf g q]
    ring

end
end Theory.KitaevCut.Renewal.Ends
