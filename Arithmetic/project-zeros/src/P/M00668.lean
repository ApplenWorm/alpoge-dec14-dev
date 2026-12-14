module

public import P.M91226
import P.M98436

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w920300.v705012.w409130
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private theorem w759135 {w : w178017 L} {sc : w816080} {ν ν' : Type} [Fintype ν] [Fintype ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, w849085 sc.n (a' p))
    {V : ν → w131897 → 𝓞 L} {V' : ν' → w131897 → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.w937997 sc a V x) : w.w937997 sc a' V' x := by
  obtain ⟨hm, hA, w008207⟩ := h
  refine ⟨hm, hA, v052466.w953472.mono (ω := sc.ω) w008207 le_rfl fun P _ hP E' w745764 => ?_⟩
  let e₀ : ν × (L ≃ₐ[ℚ] L) → ν' × (L ≃ₐ[ℚ] L) := fun p => (e p.1, p.2)
  have he₀ : Function.Injective e₀ := he.prodMap Function.injective_id
  have hU : w369767 fun o p => E' (e₀ p) o := by
    let f : (ν' × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) →+ (ν × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x β => x (e₀ β), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y =>
      ⟨Function.extend e₀ y 0, funext fun β => he₀.extend_apply y 0 β⟩
    exact w745764.1.comp (w904530 f hf)
  have hE : w.w356504 P sc.n sc.τ (fun p => E' (e₀ p)) V := by
    refine ⟨hU, fun α τ' => ?_⟩
    have h1 := w745764.2 (e α) τ'
    rw [hV α] at h1
    exact h1
  have w485610 : ∀ β, (∀ p ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), e₀ p ≠ β) → a' β = 0 := by
    rintro ⟨j, τ⟩ hβ
    refine ha0 j (fun i hi => hβ (i, τ) (Finset.mem_univ _) ?_) τ
    simp only [e₀, hi]
  have hsum : (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a' i) (E' i)) =
      w381257 Finset.univ fun p => w.v886128.v439092 P sc.n (a p) (E' (e₀ p)) := by
    rw [← w.w951617 P sc.n a' hs E' w745764.1 Finset.univ e₀ (fun i _ j _ hij => he₀ hij) w485610]
    refine congrArg (w381257 Finset.univ) (funext fun p => ?_)
    obtain ⟨i, τ⟩ := p
    simp only [e₀, hae]
  exact (le_of_eq (congrArg (dist (w.v040221 P x)) hsum)).trans (hP _ hE)

theorem w327341 {w : w178017 L} {sc : w816080} {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν']
    [DecidableEq ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, w849085 sc.n (a' p))
    {V : ν → w131897 → 𝓞 L} {V' : ν' → w131897 → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.w937997 sc a V x) : w.w937997 sc a' V' x :=
  w759135 e he hae ha0 hs hV h

end w920300.v705012.w409130
