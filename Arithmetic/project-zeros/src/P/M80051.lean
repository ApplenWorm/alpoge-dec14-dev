import P.M05175
import P.M58902
import P.M73338
import P.M30947
import P.M26845

namespace w920300.w591126

open NumberField IsDedekindDomain

theorem w012975 : w740790 :=
  w551064 v648205.v879065.w797686 w883580.w578280

theorem w457502 : w986402 :=
  w347739 w246187 v648205.v879065.w931557 v648205.v879065.w797686 v648205.v879065.w302545
    w883580.w578280

theorem w975308 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) :
    ∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, w969198 ρ v P :=
  fun v => v335278.w499763 ρ v

end w920300.w591126
