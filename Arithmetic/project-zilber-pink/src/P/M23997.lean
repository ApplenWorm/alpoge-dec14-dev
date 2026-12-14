import P.M18246
import P.M48657
import P.M80517
import P.M97746

set_option autoImplicit false
namespace w399838.w814828
open w581521
theorem w992794 (x : w196070) (w : w435519.w632332) (a : X.w064892) {F : ℕ → ℕ} {S : w911996} (g : w265480 F) (k : J.w135023 F) (n : w451509 F S) (e : w007045 F S)
    (c : X.w380182 F) (s : X.w933428 F S) (d : X.w238320 F) (h : X.w094902 F S) (m : X.w876214 F S) : X.w894110 (w733626 F) S := fun D R r₀ _ u v r2 l => by
  have l1 := J.v124077 g R
  have u1 := w882135.w959608 u l1
  have w079641 : ack 8 (F (F R)) ≤ w733626 F R := (k _).trans (w882135.w298627 g (k := 3) (by decide))
  obtain ⟨⟨c₁, c₂, a1, ζ, a2, a3⟩, b⟩ := x w S D (F (F R)) r₀ v ⟨a _ (u1.1.trans (J.v124077 g _)), e D _ u1 v,
    (n.nm D 3 _ u1 ⟨by decide, dvd_rfl, le_trans (by decide) u1.1⟩).ζ, fun t => ⟨s D _ (c D R u v t), d D _ (c D R u v t), h D _ (c D R u v t),
      fun j => m D _ j u1⟩⟩ r2 (l.trans (l1.trans (J.v124077 g _)))
  exact ⟨⟨c₁, c₂, a1.trans w079641, ζ, w693945.w658188 a2 w079641, a3⟩, fun t => (b t).imp fun _ y => y.imp fun _ y => ⟨y.1.trans w079641, y.2⟩⟩
end w399838.w814828
