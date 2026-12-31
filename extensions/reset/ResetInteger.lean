import ResetWeight

/-!
# Reduction to a comparison of two glued counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Polynomial

def load (u v : Counts n) : Counts n := fun x => (∑ y, u y) * v x

def sites (u : Counts n) : Counts n := fun x => C (n+3) * u x

def Ordered (u v : Counts n) : Prop :=
  ∀ i j : ℕ, common (sites (load u u)) (load v (insertMark v)) i j ≤
    common (load (insertMark u) u) (load (insertMark v) v) i j

theorem load_eval (s : ℝ) (u v : Counts n) :
    atPoint s (load u v) = (flat n ⬝ᵥ atPoint s u) • atPoint s v := by
  funext x
  simp only [atPoint,load,value_mul,value_sum,Pi.smul_apply,smul_eq_mul,dotProduct,
    flat,one_mul]

theorem sites_eval (s : ℝ) (u : Counts n) :
    atPoint s (sites u) = size n • atPoint s u := by
  funext x
  rw [atPoint,sites,value_mul]
  simp only [atPoint,Survival.value,map_C,eval_C,Nat.coe_castRingHom,
    Pi.smul_apply,smul_eq_mul,size,Nat.cast_add,Nat.cast_ofNat]

theorem compare_of_ordered {u v : Counts n} (h : Ordered u v) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Compare (atPoint s u) (atPoint t v) := by
  have h' := common_le h hs ht
  simp only [sites_eval,load_eval,insert_eval,dotProduct_smul,smul_dotProduct,smul_eq_mul] at h'
  unfold Compare
  linarith only [h']

def Check (n k : ℕ) : Prop := Ordered (walk n k) (walk n k)

theorem check_suffices (h : Check n k) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Compare (reach s n k) (reach t n k) := by
  simpa only [walk_eval] using compare_of_ordered h hs ht

theorem single_of_checks
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p)
    (hpos : 0 < p)
    (test : ∃ᶠ n in atTop, ∃ᶠ k in atTop, Check n (2*k)) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  apply single_of_reach hp hpos
  intro s t ht hst
  exact test.mono fun _ hn => hn.mono fun _ hk => check_suffices hk (ht.trans hst).le ht.le

end
end Theory.KitaevPauli.Ring.Reset
