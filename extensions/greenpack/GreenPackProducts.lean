import GreenPackRoutes

/-!
# Simultaneous ratio checks for every column of a row
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

def room (r s : ℕ) : Bool :=
  decide (2*2^r < 2^s) &&
  decide (2*2^(s-2) < 2^s) &&
  decide (2*(2*2^r)^2 + 2*2^(s-2) < 2^s)

def compareRow (k s p q u v : ℕ) : Bool :=
  decide (p*v ≤ q*u) && small s (s-2) k (q*u - p*v)

variable {p q u v w : ℕ}

theorem space (h : room r s = true) : 2*2^r < 2^s := by
  simp only [room,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

theorem unpack_bound (hb : 2*2^r < 2^s) (hc : small s r k w = true) (j : Fin k) :
    |unpackVec k s w j| ≤ (↑(2*2^r:ℕ):ℤ) := by
  rw [unpackVec,abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast ((small_true hb hc).2 _ j.isLt).le

theorem compare_sound (hr : room r s = true)
    (hp : p ≤ 2*2^r) (hq : q ≤ 2*2^r)
    (hu : small s r k u = true) (hv : small s r k v = true)
    (h : compareRow k s p q u v = true) (j : Fin k) :
    unpackVec k s v j * (p:ℤ) ≤ unpackVec k s u j * (q:ℤ) := by
  simp only [room,Bool.and_eq_true,decide_eq_true_eq] at hr
  simp only [compareRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : packed s (fun i => (q:ℤ) * unpackVec k s u i - (p:ℤ) * unpackVec k s v i) =
      packed s (unpackVec k s (q*u-p*v)) := by
    rw [packed_sub,packed_mul,packed_mul,packed_unpack hr.1.1 hu,packed_unpack hr.1.1 hv,
      packed_unpack hr.1.2 h.2,Int.natCast_sub h.1,Int.natCast_mul,Int.natCast_mul]
  have hx (i : Fin k) :
      |↑q * unpackVec k s u i - ↑p * unpackVec k s v i - unpackVec k s (q*u-p*v) i| < (2:ℤ)^s := by
    have hu' := mul_le_mul (show |(q:ℤ)| ≤ ↑(2*2^r:ℕ) by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hq)
      (unpack_bound hr.1.1 hu i) (abs_nonneg _) (Int.natCast_nonneg _)
    have hv' := mul_le_mul (show |(p:ℤ)| ≤ ↑(2*2^r:ℕ) by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hp)
      (unpack_bound hr.1.1 hv i) (abs_nonneg _) (Int.natCast_nonneg _)
    rw [← abs_mul] at hu' hv'
    refine (abs_sub _ _).trans_lt ((add_le_add
      ((abs_sub _ _).trans (add_le_add hu' hv'))
      (unpack_bound hr.1.2 h.2 i)).trans_lt ?_)
    rw [← two_mul,← sq]
    exact_mod_cast hr.2
  have hz := congrFun (packed_eq hx he) j
  rw [mul_comm,mul_comm _ (q:ℤ),← sub_nonneg,hz]
  exact Int.natCast_nonneg _

end
end Theory.KitaevPauli.Ring.GreenPack
