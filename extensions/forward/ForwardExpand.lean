import ForwardHistory

/-!
# Counting extra choices separately from marked copies of ordinary moves

Write a length-k polynomial in the basis X^i (1+X)^(k-i).
Here we keep its first five coefficients. The variables a, b, c and d
count paths with exactly 1, 2, 3 and 4 extra choices respectively.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

def Expansion (k m : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 ≤ f 0 ∧ f 0 ≤ m ∧
    0 ≤ a ∧ a ≤ 2*k*m ∧ 0 ≤ b ∧ b ≤ 2*k*(k-1)*m ∧ 0 ≤ c ∧ 0 ≤ d ∧
    f 1 = k*f 0 + a ∧
    2*f 2 = k*(k-1)*f 0 + 2*(k-1)*a + 2*b ∧
    6*f 3 = k*(k-1)*(k-2)*f 0 + 3*(k-1)*(k-2)*a + 6*(k-2)*b + 6*c ∧
    24*f 4 = k*(k-1)*(k-2)*(k-3)*f 0 + 4*(k-1)*(k-2)*(k-3)*a +
      12*(k-2)*(k-3)*b + 24*(k-3)*c + 24*d

def cf (p : ℕ[X]) (i : ℕ) : ℝ := p.coeff i

theorem expand_add {f g : ℕ → ℝ} (hf : Expansion x y f) (hg : Expansion x z g) :
    Expansion x (y+z) (fun i => f i + g i) := by
  obtain ⟨a,b,c,d,h0,h1,ha,u,hb,v,hc,hd,p1,p2,p3,p4⟩ := hf
  obtain ⟨A,B,C,D,g0,g1,hA,U,hB,V,hC,hD,q1,q2,q3,q4⟩ := hg
  exact ⟨a+A,b+B,c+C,d+D,add_nonneg h0 g0,add_le_add h1 g1,add_nonneg ha hA,
    by linarith only [u,U],add_nonneg hb hB,by linarith only [v,V],add_nonneg hc hC,
    add_nonneg hd hD,by linarith only [p1,q1],by linarith only [p2,q2],
    by linarith only [p3,q3],by linarith only [p4,q4]⟩

theorem expand_scale {f : ℕ → ℝ} (hf : Expansion x y f) (hz : 0 < z) :
    Expansion x (y / z) (fun i => f i / z) := by
  obtain ⟨a,b,c,d,h0,h1,ha,u,hb,v,hc,hd,p1,p2,p3,p4⟩ := hf
  refine ⟨a/z,b/z,c/z,d/z,by positivity,div_le_div_of_nonneg_right h1 hz.le,
    by positivity,?_,by positivity,?_,by positivity,by positivity,?_,?_,?_,?_⟩
  · field_simp; linarith only [u]
  · field_simp; linarith only [v]
  · field_simp; linarith only [p1]
  · field_simp; linarith only [p2]
  · field_simp; linarith only [p3]
  field_simp
  linarith only [p4]

theorem expand_sum {ι : Type} [Fintype ι] {v : ι → ℕ[X]}
    (hv : ∀ i, Expansion x y (cf (v i))) :
    Expansion x (Fintype.card ι * y) (cf (∑ i, v i)) := by
  classical
  suffices hs : ∀ s : Finset ι, Expansion x (s.card * y) (cf (∑ i ∈ s, v i)) by
    simpa only [Finset.card_univ] using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,0,0,0,?_⟩
    simp [cf]
  | @insert i s hi ih =>
    have h := expand_add (hv i) ih
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add_one,
      add_mul,one_mul,add_comm _ y]
    have add (u w : ℕ[X]) : cf (u+w) = fun i => cf u i + cf w i := by
      funext j
      simp [cf]
    rw [add]
    exact h


end
end Theory.KitaevPauli.Ring.Forward
