import InverseConeEstimate

/-!
# A whole interval with the same violating vector on each large ring
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InverseCone
open KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

theorem large_size (hα : 0 < α) (hd : 0 < d) :
    ∃ m : ℕ, ∀ n ≥ m, 18 ≤ (n+3:ℝ)*d ∧ 20 < (n+3:ℝ)*d*α^2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (18/d) (20/(d*α^2)))
  refine ⟨m,fun n hn => ?_⟩
  have z : (m:ℝ) ≤ n := by exact_mod_cast hn
  have g : max (18/d) (20/(d*α^2)) < (n:ℝ)+3 := by linarith only [hm,z]
  have x := (div_lt_iff₀ hd).mp ((le_max_left _ _).trans_lt g)
  have y := (div_lt_iff₀ (by positivity : 0 < d*α^2)).mp ((le_max_right _ _).trans_lt g)
  exact ⟨x.le,by rwa [mul_assoc]⟩

def Violates (α a b d K : ℝ) (n : ℕ) : Prop :=
  ∃ u : Vec n, InCone u ∧ 0 < nsq u ∧
    nsq (charge (n+3) α *ᵥ u) = 2 * ringE α n * nsq u ∧
    ∀ β ∈ Icc a b, (n+3:ℝ) * d * nsq (defect α β u) ≤ 5 * nsq u ∧
      form β u < -K * nsq u

/-- If the density becomes positive after a zero, there are arbitrarily
negative quadratic forms on a common interval and a common ray for each
size. The ray belongs to the ground space at a fixed preceding zero. -/
theorem obstruction (hp : FirstZero p) (h0 : 0 < p)
    (hf : ¬SingleZeroSet p) (hK : 0 ≤ K) :
    ∃ α a b d : ℝ, Window p α a b d K ∧
      ∃ m : ℕ, ∀ n ≥ m, Violates α a b d K n := by
  obtain ⟨α,a,b,d,h⟩ := window_exists hp h0 hf hK
  obtain ⟨m,hm⟩ := large_size h.pos h.margin
  refine ⟨α,a,b,d,h,m,?_⟩
  intro n hn
  obtain ⟨u,hc,hu,he⟩ := ground_vector h.mem n
  refine ⟨u,hc,hu,he,?_⟩
  intro β hβ
  obtain ⟨h1,h2⟩ := hm n hn
  have w := h.bound hβ h1 he
  exact ⟨w,h.strict hK hβ hu h2 w⟩

def Lower (β K : ℝ) (n : ℕ) : Prop :=
  ∀ u : Vec n, InCone u → -K * nsq u ≤ form β u

/-- One test point per subinterval suffices. The chosen point may
depend on the size, and the lower bound need not be zero. -/
def Checks (p K : ℝ) : Prop :=
  ∀ a b : ℝ, p < a → a < b → b < 1/2 →
    ∀ m : ℕ, ∃ n ≥ m, ∃ β ∈ Icc a b, Lower β K n

theorem single_of_checks (hp : FirstZero p) (h0 : 0 < p)
    (hK : 0 ≤ K) (hc : Checks p K) : SingleZeroSet p := by
  by_contra hf
  obtain ⟨α,a,b,d,h,m,hm⟩ := obstruction hp h0 hf hK
  obtain ⟨n,hn,β,hβ,hc⟩ := hc a b (h.left.trans_lt h.first) h.width h.last m
  obtain ⟨u,hu,_,_,he⟩ := hm n hn
  exact (he β hβ).2.not_ge (hc u hu)

end
end Theory.KitaevPauli.Ring.InverseCone
