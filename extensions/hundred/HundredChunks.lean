import Kitaev.Cut.Tab

/-! Join eight blocks of fifty rows. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Count.Hundred.Tables
open Pack

theorem chunks1 {F : ℕ → Bool} (h0 : every (fun p => F (Nat.add 0 p)) 50 = true) (h1 : every (fun p => F (Nat.add 50 p)) 50 = true)
    (h2 : every (fun p => F (Nat.add 100 p)) 50 = true) (h3 : every (fun p => F (Nat.add 150 p)) 50 = true) (h4 : every (fun p => F (Nat.add 200 p)) 50 = true)
    (h5 : every (fun p => F (Nat.add 250 p)) 50 = true) (h6 : every (fun p => F (Nat.add 300 p)) 50 = true) (h7 : every (fun p => F (Nat.add 350 p)) 50 = true) :
    ∀ p < 400, F p = true := by
  have k : ∀ a : ℕ, every (fun p => F (Nat.add a p)) 50 = true → ∀ p, a ≤ p → p < a+50 → F p = true := fun a h p h1 h2 => by
    have : F (a+(p-a)) = true := every_eq.1 h (p-a) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  intro p hp
  rcases Nat.lt_or_ge p 50 with c | c
  · exact k 0 h0 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 100 with c | c
  · exact k 50 h1 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 150 with c | c
  · exact k 100 h2 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 200 with c | c
  · exact k 150 h3 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 250 with c | c
  · exact k 200 h4 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 300 with c | c
  · exact k 250 h5 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 350 with c | c
  · exact k 300 h6 p (by omega) (by omega)
  · exact k 350 h7 p (by omega) (by omega)

theorem chunks {F : ℕ → ℕ → Bool} (h0 : every (fun p => every (F (Nat.add 0 p)) 400) 50 = true) (h1 : every (fun p => every (F (Nat.add 50 p)) 400) 50 = true)
    (h2 : every (fun p => every (F (Nat.add 100 p)) 400) 50 = true) (h3 : every (fun p => every (F (Nat.add 150 p)) 400) 50 = true)
    (h4 : every (fun p => every (F (Nat.add 200 p)) 400) 50 = true) (h5 : every (fun p => every (F (Nat.add 250 p)) 400) 50 = true)
    (h6 : every (fun p => every (F (Nat.add 300 p)) 400) 50 = true) (h7 : every (fun p => every (F (Nat.add 350 p)) 400) 50 = true) :
    ∀ p < 400, ∀ s < 400, F p s = true :=
  fun p hp => every_eq.1 (chunks1 (F := fun p => every (F p) 400) h0 h1 h2 h3 h4 h5 h6 h7 p hp)

theorem rows_ok {R : Code} {MK : ℕ} (e : MK = pk (fun _ => 2^17-1) 400) (h : every (fun p => small MK (R p)) 400 = true) : ∀ s < 400, Row 400 (R s) :=
  fun s hs => small_sound (e ▸ every_eq.1 h s hs)

theorem cap_ok {R : Code} {HO CP : ℕ} (e : HO = pk (fun _ => 2^31) 400) (e' : CP = pk (fun _ => 78643) 400) (r : ∀ s < 400, Row 400 (R s))
    (h : every (fun p => lane HO (R p) CP) 400 = true) : ∀ m < 400, ∀ q < 400, dig (R m) q ≤ 78643 := by
  intro m hm q hq
  have h : lane HO (R m) CP = true := every_eq.1 h m hm
  rw [e, e', ← unpack (R m) 400 (r m hm).1] at h
  exact lane_sound (fun i hi => ((r m hm).2 i hi).trans (by norm_num)) (fun _ _ => by norm_num) h q hq

end Theory.KitaevCut.Count.Hundred.Tables
