module
public import P.M26425
import P.M99787

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField Module IsDedekindDomain

attribute [-instance] w596018.v398430

private lemma w199200 {F : Type} [Field F] [Algebra ℚ F] (x : F) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 0)
        (w356589.map (algebraMap (𝓞 ℚ) ℚ)) = x * (x - 1) := by
  simp [w356589]

private lemma w501499 {F : Type} [Field F] [Algebra ℚ F] {x : F} (hx : x ≠ 0) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 1)
        (w356589.map (algebraMap (𝓞 ℚ) ℚ)) = (x - 1) / x ^ 2 := by
  simp [w356589]
  field_simp

private lemma w172348
    (w573381 : w481650.w936987 w380778 w356589)
    {F : Type} [Field F] [NumberField F] [Algebra ℚ F] {x : F} (hx : x ≠ 0)
    {w : HeightOneSpectrum (𝓞 F)}
    (hw : w481650.w319065 w380778 ![1, x] w) :
    w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1 := by
  obtain ⟨b, -, -, hlt⟩ := hw w356589 w573381
  by_contra! w713276
  obtain ⟨h1, h2⟩ := w713276
  change Fin 2 at b
  fin_cases b
  · have e := w199200 (F := F) x
    erw [e] at hlt
    rw [map_mul, h1, h2, mul_one] at hlt
    exact lt_irrefl _ hlt
  · have e := w501499 (F := F) hx
    erw [e] at hlt
    rw [map_div₀, map_pow, h1, h2, one_pow, div_one] at hlt
    exact lt_irrefl _ hlt

private lemma w835264 {α : Type*} {p q : α → Prop} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hq : {a | q a}.Finite) (h : ∀ a, p a → q a) :
    (∑ᶠ (a : α) (_ : p a), f a) ≤ ∑ᶠ (a : α) (_ : q a), f a := by
  have hp : {a | p a}.Finite := hq.subset fun a ha => h a ha
  change (∑ᶠ (a : α) (_ : a ∈ {a | p a}), f a) ≤ ∑ᶠ (a : α) (_ : a ∈ {a | q a}), f a
  rw [finsum_mem_eq_finite_toFinset_sum f hp, finsum_mem_eq_finite_toFinset_sum f hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => hq.mem_toFinset.2 (h a (hp.mem_toFinset.1 ha))) fun a _ _ => hf a

theorem w349778 : w634500 := by
  classical
  intro w573381 F _ _ inst x hx0 hx1
  have w132172 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    refine (w387988.w241348 x ∪ w387988.w241348 (x - 1)).finite_toSet.subset ?_
    intro v hv'
    rcases hv' with h | h
    · exact Finset.mem_union_left _ ((w387988.w172054 hx0).2 h)
    · exact Finset.mem_union_right _ ((w387988.w172054 w132172).2 h)
  have hsum := w835264 (f := fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) (fun _ => Real.log_natCast_nonneg _) hS
      (p := fun w => w481650.w319065 w380778 ![1, x] w)
      fun w hw => w172348 w573381 hx0 hw
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  unfold w596018.w371612 w351061.w647290
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

end w439130.V.w052580
