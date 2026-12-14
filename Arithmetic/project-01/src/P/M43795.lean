import P.M05671
set_option autoImplicit false

namespace w456828.B.w472507
open MvPolynomial w901613 w439130.V.w618655
open Fintype (card)

theorem w876644 {σ τ F : Type} [CommRing F] {e : ℕ} {s : σ → F} {t : τ → F} (f : σ → τ) (i : Function.Injective f) (k : ∀ a, t (f a) = s a) :
    w536890 e s → w536890 e t := fun ⟨H, a, b, c⟩ =>
  ⟨rename f H, (map_ne_zero_iff _ (rename_injective f i)).2 a, (w283160 σ τ e e H H).2.2.2.2.2.2.2.2.2.1 b f, by
    rw [aeval_rename, show t ∘ f = s from funext k, c]⟩

end w456828.B.w472507
