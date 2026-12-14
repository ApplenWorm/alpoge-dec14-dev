module
public import P.M15158

@[expose] public section

noncomputable section
namespace w439130.w056610.w142954
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w564828

variable {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}

private theorem w713358 {L : Type} [Field L] {σ : Type} (O : ValuationSubring L) (y : σ → L)
    (hy : ∀ i, y i ∈ O) (p : MvPolynomial σ ℤ) : aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

private theorem w600357 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (h : O.valuation c = 1) : c ≠ 0 ∧ c ∈ O ∧ c⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff c).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    rw [map_zero] at h
    exact zero_ne_one h
  · rw [map_inv₀, h, inv_one]

private theorem w234142 {L : Type} [Field L] (a x J J' : L) (hx : x ≠ 0) (w513829 : J ≠ 0)
    (hJ' : J' ≠ 0) :
    a / (x ^ k * J ^ m) = a / (x ^ k * J' ^ m) * (J' / J) ^ m := by
  rw [div_pow]
  field_simp

theorem w527509 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

theorem w978000 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c ∈ O) (h' : c⁻¹ ∈ O) : O.valuation c = 1 :=
  le_antisymm ((O.valuation_le_one_iff c).2 h) (w527509 O hc h')

theorem w579053 (hF : w369756 P m k u f) :
    ∃ I : Fin P.n → Fin t, P.w965591 (u ∘ I) ≠ 0 := by
  obtain ⟨I, hI, -⟩ :=
    hF ⊤ 0 (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
  exact ⟨I, hI⟩

theorem w660695 (hF : w369756 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O)
    (I : Fin P.n → Fin t) (hI0 : P.w965591 (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, P.w965591 (u ∘ I') ≠ 0 →
      P.w965591 (u ∘ I') / P.w965591 (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.w965591 (u ∘ I) ^ m) ∈ O := by
  obtain ⟨I', hI', hf, -⟩ := hF O b hQ hb
  rw [w234142 _ _ _ _ (P.x_ne b) hI0 hI']
  exact mul_mem (hf i) (pow_mem (hI I' hI') m)

theorem w055078 (hF : w369756 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (I : Fin P.n → Fin t) (hI0 : P.w965591 (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.w965591 (u ∘ I') ≠ 0 →
      P.w965591 (u ∘ I') / P.w965591 (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.w965591 (u ∘ I) ^ m) ∈ O ∨
      ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', hf, hu⟩ := hF O b hQ hb
  have w573381 := hu ⟨j, w978000 O hj0 (w713358 O _ hb _) hj⟩
  by_cases w264725 : ∀ l, I' l ∈ U
  · left
    rw [w234142 _ _ _ _ (P.x_ne b) hI0 hI']
    exact mul_mem (hf i) (pow_mem (hI I' w264725 hI') m)
  · push Not at w264725
    obtain ⟨l, hl⟩ := w264725
    exact Or.inr ⟨I' l, hl, w600357 O (w573381 l)⟩

theorem w815830 (hF : w369756 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.w965591 (u ∘ I) = 0) :
    ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', -, hu⟩ := hF O b hQ hb
  have w573381 := hu ⟨j, w978000 O hj0 (w713358 O _ hb _) hj⟩
  by_cases w264725 : ∀ l, I' l ∈ U
  · exact absurd (hU I' w264725) hI'
  · push Not at w264725
    obtain ⟨l, hl⟩ := w264725
    exact ⟨I' l, hl, w600357 O (w573381 l)⟩

end w439130.w056610.w142954
