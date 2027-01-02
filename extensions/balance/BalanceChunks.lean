import Kitaev.Cut.Tab

/-! Join 32 blocks of 25 rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Count.Balance.Tables
open Pack

theorem chunks1 {F : ℕ → Bool}
    (h0 : every (fun p => F (Nat.add 0 p)) 25 = true) (h1 : every (fun p => F (Nat.add 25 p)) 25 = true)
    (h2 : every (fun p => F (Nat.add 50 p)) 25 = true) (h3 : every (fun p => F (Nat.add 75 p)) 25 = true)
    (h4 : every (fun p => F (Nat.add 100 p)) 25 = true) (h5 : every (fun p => F (Nat.add 125 p)) 25 = true)
    (h6 : every (fun p => F (Nat.add 150 p)) 25 = true) (h7 : every (fun p => F (Nat.add 175 p)) 25 = true)
    (h8 : every (fun p => F (Nat.add 200 p)) 25 = true) (h9 : every (fun p => F (Nat.add 225 p)) 25 = true)
    (h10 : every (fun p => F (Nat.add 250 p)) 25 = true) (h11 : every (fun p => F (Nat.add 275 p)) 25 = true)
    (h12 : every (fun p => F (Nat.add 300 p)) 25 = true) (h13 : every (fun p => F (Nat.add 325 p)) 25 = true)
    (h14 : every (fun p => F (Nat.add 350 p)) 25 = true) (h15 : every (fun p => F (Nat.add 375 p)) 25 = true)
    (h16 : every (fun p => F (Nat.add 400 p)) 25 = true) (h17 : every (fun p => F (Nat.add 425 p)) 25 = true)
    (h18 : every (fun p => F (Nat.add 450 p)) 25 = true) (h19 : every (fun p => F (Nat.add 475 p)) 25 = true)
    (h20 : every (fun p => F (Nat.add 500 p)) 25 = true) (h21 : every (fun p => F (Nat.add 525 p)) 25 = true)
    (h22 : every (fun p => F (Nat.add 550 p)) 25 = true) (h23 : every (fun p => F (Nat.add 575 p)) 25 = true)
    (h24 : every (fun p => F (Nat.add 600 p)) 25 = true) (h25 : every (fun p => F (Nat.add 625 p)) 25 = true)
    (h26 : every (fun p => F (Nat.add 650 p)) 25 = true) (h27 : every (fun p => F (Nat.add 675 p)) 25 = true)
    (h28 : every (fun p => F (Nat.add 700 p)) 25 = true) (h29 : every (fun p => F (Nat.add 725 p)) 25 = true)
    (h30 : every (fun p => F (Nat.add 750 p)) 25 = true) (h31 : every (fun p => F (Nat.add 775 p)) 25 = true) :
    ∀ p < 800, F p = true := by
  have k : ∀ a : ℕ, every (fun p => F (Nat.add a p)) 25 = true → ∀ p, a ≤ p → p < a+25 → F p = true := fun a h p h1 h2 => by
    have : F (a+(p-a)) = true := every_eq.1 h (p-a) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  intro p hp
  rcases Nat.lt_or_ge p 25 with c | c
  · exact k 0 h0 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 50 with c | c
  · exact k 25 h1 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 75 with c | c
  · exact k 50 h2 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 100 with c | c
  · exact k 75 h3 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 125 with c | c
  · exact k 100 h4 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 150 with c | c
  · exact k 125 h5 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 175 with c | c
  · exact k 150 h6 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 200 with c | c
  · exact k 175 h7 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 225 with c | c
  · exact k 200 h8 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 250 with c | c
  · exact k 225 h9 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 275 with c | c
  · exact k 250 h10 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 300 with c | c
  · exact k 275 h11 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 325 with c | c
  · exact k 300 h12 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 350 with c | c
  · exact k 325 h13 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 375 with c | c
  · exact k 350 h14 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 400 with c | c
  · exact k 375 h15 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 425 with c | c
  · exact k 400 h16 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 450 with c | c
  · exact k 425 h17 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 475 with c | c
  · exact k 450 h18 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 500 with c | c
  · exact k 475 h19 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 525 with c | c
  · exact k 500 h20 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 550 with c | c
  · exact k 525 h21 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 575 with c | c
  · exact k 550 h22 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 600 with c | c
  · exact k 575 h23 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 625 with c | c
  · exact k 600 h24 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 650 with c | c
  · exact k 625 h25 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 675 with c | c
  · exact k 650 h26 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 700 with c | c
  · exact k 675 h27 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 725 with c | c
  · exact k 700 h28 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 750 with c | c
  · exact k 725 h29 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 775 with c | c
  · exact k 750 h30 p (by omega) (by omega)
  exact k 775 h31 p (by omega) (by omega)

theorem chunks {F : ℕ → ℕ → Bool}
    (h0 : every (fun p => every (F (Nat.add 0 p)) 800) 25 = true) (h1 : every (fun p => every (F (Nat.add 25 p)) 800) 25 = true)
    (h2 : every (fun p => every (F (Nat.add 50 p)) 800) 25 = true) (h3 : every (fun p => every (F (Nat.add 75 p)) 800) 25 = true)
    (h4 : every (fun p => every (F (Nat.add 100 p)) 800) 25 = true) (h5 : every (fun p => every (F (Nat.add 125 p)) 800) 25 = true)
    (h6 : every (fun p => every (F (Nat.add 150 p)) 800) 25 = true) (h7 : every (fun p => every (F (Nat.add 175 p)) 800) 25 = true)
    (h8 : every (fun p => every (F (Nat.add 200 p)) 800) 25 = true) (h9 : every (fun p => every (F (Nat.add 225 p)) 800) 25 = true)
    (h10 : every (fun p => every (F (Nat.add 250 p)) 800) 25 = true) (h11 : every (fun p => every (F (Nat.add 275 p)) 800) 25 = true)
    (h12 : every (fun p => every (F (Nat.add 300 p)) 800) 25 = true) (h13 : every (fun p => every (F (Nat.add 325 p)) 800) 25 = true)
    (h14 : every (fun p => every (F (Nat.add 350 p)) 800) 25 = true) (h15 : every (fun p => every (F (Nat.add 375 p)) 800) 25 = true)
    (h16 : every (fun p => every (F (Nat.add 400 p)) 800) 25 = true) (h17 : every (fun p => every (F (Nat.add 425 p)) 800) 25 = true)
    (h18 : every (fun p => every (F (Nat.add 450 p)) 800) 25 = true) (h19 : every (fun p => every (F (Nat.add 475 p)) 800) 25 = true)
    (h20 : every (fun p => every (F (Nat.add 500 p)) 800) 25 = true) (h21 : every (fun p => every (F (Nat.add 525 p)) 800) 25 = true)
    (h22 : every (fun p => every (F (Nat.add 550 p)) 800) 25 = true) (h23 : every (fun p => every (F (Nat.add 575 p)) 800) 25 = true)
    (h24 : every (fun p => every (F (Nat.add 600 p)) 800) 25 = true) (h25 : every (fun p => every (F (Nat.add 625 p)) 800) 25 = true)
    (h26 : every (fun p => every (F (Nat.add 650 p)) 800) 25 = true) (h27 : every (fun p => every (F (Nat.add 675 p)) 800) 25 = true)
    (h28 : every (fun p => every (F (Nat.add 700 p)) 800) 25 = true) (h29 : every (fun p => every (F (Nat.add 725 p)) 800) 25 = true)
    (h30 : every (fun p => every (F (Nat.add 750 p)) 800) 25 = true) (h31 : every (fun p => every (F (Nat.add 775 p)) 800) 25 = true) :
    ∀ p < 800, ∀ s < 800, F p s = true :=
  fun p hp => every_eq.1 (chunks1 (F := fun p => every (F p) 800) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 p hp)

theorem rows_ok {R : Code} {MK : ℕ} (e : MK = pk (fun _ => 2^17-1) 800) (h : every (fun p => small MK (R p)) 800 = true) : ∀ s < 800, Row 800 (R s) :=
  fun s hs => small_sound (e ▸ every_eq.1 h s hs)

end Theory.KitaevCut.Count.Balance.Tables
