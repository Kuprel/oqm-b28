import HalfSiteSelect

/-!
# Factor the directed field through the selected configurations
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.HalfSite
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem project (hi : i < n+1) :
    (take n i)ᵀ * take n i = (raise (n+1) i)ᵀ * raise (n+1) i := by
  induction i generalizing n with
  | zero =>
    rw [start,take,raise]
    let X := (fromBlocks 0 0 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
    change fromRows (1 : Mat n) (0 : Mat n) * fromCols (1 : Mat n) (0 : Mat n) = Xᵀ * X
    unfold X
    rw [fromRows_mul_fromCols,fromBlocks_transpose,fromBlocks_multiply]
    simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      let A := take n i
      let B := raise (n+1) i
      change (fromBlocks A 0 0 A)ᵀ * fromBlocks A 0 0 A =
        (fromBlocks B 0 0 (-B))ᵀ * fromBlocks B 0 0 (-B)
      rw [fromBlocks_transpose,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
      simp [A,B,ih (Nat.lt_of_succ_lt_succ hi)]

theorem field_project (hi : i < n+1) :
    raise (n+1) i * (take n i)ᵀ * take n i = raise (n+1) i := by
  rw [Matrix.mul_assoc,project hi]
  have h := OneField.square (n+1) i
  rw [← combine hi,add_mul,mul_add,mul_add,nil,zero_add,← transpose_mul,nil,transpose_zero,add_zero] at h
  have e := congrArg (fun X => raise (n+1) i * X) h
  rw [mul_add,← Matrix.mul_assoc,nil,zero_mul,zero_add,mul_one] at e
  exact e

def embed (n i : ℕ) := raise (n+1) i * (take n i)ᵀ

theorem split (hi : i < n+1) :
    embed n i * take n i = raise (n+1) i := field_project hi

theorem norm (hi : i < n+1) : (embed n i)ᵀ * embed n i = 1 := by
  rw [embed,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc _ (raise (n+1) i),
    ← project hi,Matrix.mul_assoc,onto hi,Matrix.mul_one,onto hi]

theorem select (hi : i < n+1) : (embed n i)ᵀ * raise (n+1) i = take n i := by
  rw [← split hi,← Matrix.mul_assoc,norm hi,Matrix.one_mul]

end
end Theory.KitaevCut.HalfSite
