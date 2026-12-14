module
public import P.M97470
public import P.M53352
public import P.M20123
public import P.M19351
public import P.M81906

@[expose] public section

namespace w439130.v262029.w988133.v645707
open w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160 w439130.V.v817492.w303081

theorem w203627 (hn : w038515) (hs : w265695) : w007300 := by
  intro a G G' w424931 hq hinv γ σ K _ _ _ _ iA s r g 𝒮 ρ c T w769879 t ϑ H ha w240261 hH hc hT hW w159613 hreg E _ _ z t₀ w741417 h hz
    hr0 hs0
  have : CharZero K := algebraRat.charZero K
  have e : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have hsq := w430096 w424931.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have h1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
  have w860464 : (1:ℝ) ≤ G g := by exact_mod_cast h1
  rcases hs a G w424931.1 (hn a G w424931.1 hinv hq) γ σ s r (G g) 𝒮 ρ c t ϑ (G g * H) K T w769879 ha w240261 (by nlinarith) hc
    hreg hT hW w159613 E z t₀ w741417 h hz hr0 hs0 with ⟨P, h0, hd, hh, w573381⟩ | h
  · left
    have a1 : G g ≤ G^[6] (G g) := Function.id_le_iterate_of_id_le (f := G) hle 6 (G g)
    have a2 : G^[6] (G g) * G g ≤ G (G^[6] (G g)) := le_trans (by nlinarith) (hsq _)
    have a3 : G (G^[6] (G g)) ≤ G' g := by
      refine le_trans (hle _) (le_trans (le_of_eq ?_) (w424931.2 g))
      simp [Function.iterate_succ_apply']
    have w560602 : ((G^[6] (G g) : ℕ) : ℝ) * G g ≤ G' g := by exact_mod_cast a2.trans a3
    refine ⟨P, h0, hd.trans (by nlinarith), fun α => (hh α).trans ?_, w573381⟩
    have := abs_nonneg h
    have n : (0:ℝ) ≤ (G^[6] (G g) : ℕ) := Nat.cast_nonneg _
    have w747348 : G g * H + |h| ≤ G g * (H + |h|) := by nlinarith
    calc _ ≤ ((G^[6] (G g) : ℕ) : ℝ) * (G g * (H + |h|)) := by gcongr
      _ = ((G^[6] (G g) : ℕ) : ℝ) * G g * (H + |h|) := by ring
      _ ≤ _ := by gcongr
  · exact Or.inr h

theorem w367144 : w964330 :=
  w338557 w382450.w243311 w794201
    (w203627 w025850 w054404)

end w439130.v262029.w988133.v645707
