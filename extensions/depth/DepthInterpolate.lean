import DepthRange

/-!
# Intermediate certificates

At any rational fraction of the distance between two nodes we can
construct another node. This lets the table argument stop partway
between the two input certificates. All the interpolation losses are
included in the new rational constants.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Depth
open Window

def interpolate (t x y : ℚ) := (1-t)*x + t*y

def NumW.intermediate (a b : NumW) (t : ℚ) : NumW :=
  let loss := t*(1-t)*(b.e-a.e)^2*(801/800)
  ⟨interpolate t a.e b.e, interpolate t a.E b.E, interpolate t a.d b.d + loss,
    interpolate t a.c b.c + 5*loss, interpolate t a.q b.q + 7*loss,
    fun i => interpolate t (a.dr i) (b.dr i) + loss⟩

def NumN.intermediate (a b : NumN) (t : ℚ) : NumN :=
  let loss := CQ*(t*(1-t)*(b.e-a.e)^2)
  ⟨interpolate t a.e b.e, interpolate t a.n b.n + loss, interpolate t a.m b.m,
    interpolate t a.c0 b.c0 + 3*loss, interpolate t a.c1 b.c1 + 2*loss,
    interpolate t a.c2 b.c2 + 4*loss⟩

theorem NodeW.intermediate {a b : NumW} (ha : NodeW a) (hb : NodeW b)
    {t : ℚ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : NodeW (a.intermediate b t) := by
  obtain ⟨A, ⟨X⟩⟩ := ha
  obtain ⟨B, ⟨Y⟩⟩ := hb
  have lo : 0 ≤ (t:ℝ) := by exact_mod_cast t0
  have hi : (t:ℝ) ≤ 1 := by exact_mod_cast t1
  let z := (t:ℝ)*(1-t)*((b.e:ℝ)-a.e)^2*(801/800)
  let r := a.intermediate b t
  have ce : (r.e:ℝ) = (1-(t:ℝ))*a.e + t*b.e := by
    simp only [r, NumW.intermediate, interpolate]; push_cast; rfl
  have cE : (r.E:ℝ) = (1-(t:ℝ))*a.E + t*b.E := by
    simp only [r, NumW.intermediate, interpolate]; push_cast; rfl
  have cd : (r.d:ℝ) = (1-(t:ℝ))*a.d + t*b.d + z := by
    simp only [r, NumW.intermediate, interpolate]; push_cast; rfl
  have cc : (r.c:ℝ) = (1-(t:ℝ))*a.c + t*b.c + (↑(5:ℕ):ℝ)*z := by
    simp only [r, NumW.intermediate, interpolate]; push_cast; rfl
  have cq : (r.q:ℝ) = (1-(t:ℝ))*a.q + t*b.q + ((↑(5:ℕ):ℝ)+2)*z := by
    simp only [r, NumW.intermediate, interpolate, z]; push_cast; ring
  have cr : (fun i => (r.dr i:ℝ)) = fun i => (1-(t:ℝ))*a.dr i + t*b.dr i + z := by
    funext i
    simp only [r, NumW.intermediate, interpolate]; push_cast; rfl
  change NodeW r
  rw [NodeW, ce, cE, cd, cc, cq, cr]
  refine ⟨A.mix B (by norm_num) (by norm_num) (by norm_num) lo hi (D := z)
    (by unfold z; norm_num), ⟨?_⟩⟩
  exact X.mix Y (by norm_num) (by norm_num) (by norm_num) lo hi (D := z) (by unfold z; norm_num)

theorem NodeN.intermediate {a b : NumN} (ha : NodeN a) (hb : NodeN b)
    {t : ℚ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : NodeN (a.intermediate b t) := by
  obtain ⟨A⟩ := ha
  obtain ⟨B⟩ := hb
  have lo : 0 ≤ (t:ℝ) := by exact_mod_cast t0
  have hi : (t:ℝ) ≤ 1 := by exact_mod_cast t1
  let x : Fin 3 → ℝ := ![a.c0,a.c1,a.c2]
  let y : Fin 3 → ℝ := ![b.c0,b.c1,b.c2]
  unfold NodeN
  simp only [NumN.intermediate, interpolate]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
  exact ⟨NoiseCert.mix (c₁ := x) (c₂ := y) A B lo hi CQ0 le_rfl⟩

end Theory.KitaevCut.Count.Depth
