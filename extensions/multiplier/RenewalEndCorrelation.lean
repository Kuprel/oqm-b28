import RenewalUnweighted

/-!
# Correlation with a short column

The prefix and suffix sums here read finite matching columns. They
allow the middle to cross an entire inserted word without truncating
either of the two infinite end series.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Transfer Galerkin
noncomputable section

variable {n m : ℕ} {f p q : Series}

theorem pair_left_add {u v w : Series} (hu : Fast u) (hv : Fast v) (hw : Fast w) :
    pair 1 (u+v) w = pair 1 u w + pair 1 v w := by
  rw [pair_comm,pair_add hw.finite hu.finite hv.finite,pair_comm w u,pair_comm w v]

def before (n : ℕ) (f p : Series) : Series :=
  fun t => along n f (fun a => p (a ++ t))

def after (n : ℕ) (f p : Series) : Series :=
  reflected (before n (reflected f) (reflected p))

theorem before_step (n : ℕ) (f p : Series) :
    before (n+1) f p = f [] • p + before n (tailAt false f) (tailAt false p) +
      before n (tailAt true f) (tailAt true p) := by
  funext t
  rfl

theorem before_empty (n : ℕ) (f p : Series) : before n f p [] = along n f p := by
  simp [before]

theorem after_value (n : ℕ) (f p : Series) (t : Word) :
    after n f p t = along n f (fun b => p (t ++ b)) := by
  rw [after,reflected,before,← reflected_along n f]
  simp only [reflected,List.reverse_append,List.reverse_reverse]
  rfl

theorem fast_before (hp : Fast p) (n : ℕ) (f : Series) : Fast (before n f p) := by
  induction n generalizing f p with
  | zero =>
    apply Stops.fast (n := 0)
    intro w _
    rfl
  | succ n ih =>
    rw [before_step]
    exact ((hp.scaled _).add (ih (hp.tail false) _)).add (ih (hp.tail true) _)

theorem fast_after (hp : Fast p) (n : ℕ) (f : Series) : Fast (after n f p) :=
  margin_reverse (fast_before (margin_reverse hp) n _)

theorem pair_before (hf : Stops n f) (hp : Fast p) (hq : Fast q) :
    pair 1 (f ⋆ᵣ p) q = pair 1 p (before n f q) := by
  induction n generalizing f q with
  | zero =>
    have he : f = 0 := funext (fun w => hf w (Nat.zero_le _))
    have hz : before 0 f q = 0 := by funext w; rfl
    rw [hz,he,Renewal.zero_mul]
    simp [pair,coord]
  | succ n ih =>
    have ht (i : Bool) : Stops n (tailAt i f) := hf.bit false i
    have hh (i : Bool) : pair 1 (tailAt i (f ⋆ᵣ p)) (tailAt i q) =
        f [] * pair 1 (tailAt i p) (tailAt i q) +
        pair 1 p (before n (tailAt i f) (tailAt i q)) := by
      rw [tailAt_mul,pair_left_add ((hp.tail i).scaled _)
        ((ht i).fast.cat hp) (hq.tail i),scale_pair,ih (ht i) (hq.tail i)]
    have he (i : Bool) := fast_before (hq.tail i) n (tailAt i f)
    rw [pair_bits (hf.fast.cat hp) hq,hh,hh,before_step,
      pair_add hp.finite (((hq.scaled (f [])).add (he false)).finite) (he true).finite,
      pair_add hp.finite (hq.scaled _).finite (he false).finite,pair_scale,pair_bits hp hq]
    simp only [mul]
    ring

theorem pair_after (hf : Stops n f) (hp : Fast p) (hq : Fast q) :
    pair 1 (p ⋆ᵣ f) q = pair 1 p (after n f q) := by
  rw [← pair_reverse,Tree.reflected_mul,pair_before hf.mirror
    (margin_reverse hp) (margin_reverse hq),← pair_reverse p,after,twice]

end
end Theory.KitaevCut.Renewal.Ends
