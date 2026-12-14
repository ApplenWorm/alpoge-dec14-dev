module
public import P.M93821

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w567058

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

def w581582 : w561867 Unit Empty (Fin 2) := (Equiv.sumEmpty _ _).trans (Equiv.punitProd _)

variable {Pl w776805 σ : Type} (e : w561867 Pl w776805 σ)

def w109165 (π : Pl) (i : Fin 2) : σ := e (Sum.inl (π, i))

theorem w447213 (π : Pl) : Function.Injective (w109165 e π) := fun i j hij => by
  have h := e.injective hij
  simpa using h

def w314290 (g : w566519) (m l L : ℕ) : ℕ → ℝ → ℝ≥0 := w883580.v108763 m (⋃ i ∈ Finset.Ico l (l + L), g.w158275 i)

theorem w314683 [Fintype σ] {c : ℕ} {sc : w816080} {g : w566519} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ}
    {N Q : σ → ℕ} {H : ℝ} (h : w780015 c sc g e st m l L q₀ N Q H) (π : Pl) :
    w780015 c sc g w581582 (fun i => st (w109165 e π i)) m l L q₀ (fun i => N (w109165 e π i))
      (fun i => Q (w109165 e π i)) H where
  prime := h.prime
  w775467 := h.w775467
  w599225 := h.w599225
  w773369 := h.w773369
  depth := h.depth
  w321324 := fun _ => h.w321324 _
  le_one := fun _ => h.le_one _
  tiles := fun _ => h.tiles _
  supp := fun _ => h.supp _
  w284285 := fun _ m μ => h.w284285 π m μ
  w265841 := fun _ => h.w265841 _
  w118401 := fun _ => h.w118401 _
  w328857 := fun _ => h.w328857 _
  w833329 := fun _ => h.w833329 π
  w311812 := fun _ => h.w311812 _
  w587268 := h.w587268
  w821431 := h.w821431
  card_le := by
    have hc := Fintype.card_le_of_injective _ (w447213 e π)
    calc (Fintype.card (Fin 2) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hc
      _ ≤ _ := h.card_le

end w920300.v307400.w567058
