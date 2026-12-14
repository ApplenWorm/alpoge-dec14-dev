module
public import P.M81056
public import P.M30311
public import P.M61059
public import P.M91116
public import P.M73806

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem w752605 (w703352 : w293809) : w512307 := by
  intro F _ _ W p v hΔ hp w710571 hj w890153
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases lt_or_ge p 5 with w729210 | w729210
  · omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hs⟩ := w890153
  obtain ⟨ρ, hρ, hsum⟩ := w157712 w703352 W p hΔ (by omega) e he hs
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) W.Δ)
    (by norm_num : 0 < 12)
  obtain ⟨L, _, _, _, _, ι, w977210, eL, w382336, w428092, w842380, hsL⟩ :=
    w607578 F W p e he.1 hs u
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have w625572 : w977210 ^ 12 = algebraMap F L W.Δ := by
    apply hinj
    rw [map_pow, w382336, hu, AlgHom.commutes]
  have w586594 : ∀ c, algebraMap F L (ρ c) = w546650 (W.baseChange L) p (eL (w939541 p c)) := by
    intro c
    apply hinj
    rw [AlgHom.commutes, hρ c, ← w428092, w994097 F L (AlgebraicClosure F) W ι p]
  obtain ⟨P, W', e', hD⟩ :=
    w696828 W hΔ p w729210 v w710571 hj w977210 w625572 eL w842380 hsL ρ w586594 (hsum v)
  have w777271 := w910494 hD
  have w472461 := (w297781 v hp w710571).2
  have : (p : ℤ) ≤ 144 * (finrank ℚ F : ℤ) + 1 := by omega
  exact_mod_cast this

end w387988
