import P.M64480

set_option autoImplicit false
noncomputable section
namespace w299695
open w810138 MvPolynomial
structure w409063 : Prop where
  w586532 : w810138.v972529
  w173102 : w810138.w311857
  w223854 : w810138.w973823
  w978231 : w810138.w753698
  w888149 : w810138.w997614
  w639441 : w810138.w502810
  w708259 : w810138.w112019
  w524808 : w810138.v011509
  w678233 : w810138.w089537
  w067705 : w810138.F.w701412
  w294458 : w810138.F.v575289
  w227671 : w810138.F.v952115
  w177008 : w810138.F.w513889
  w602140 : w810138.F.w738794
  w398042 : w810138.F.w966260
  w508321 : w810138.F.w260135
  w913482 : w810138.F.w645496
  w649489 : w810138.F.w881752
  w464591 : w810138.F.w781405
  w948529 : w810138.F.w410957
  w505413 : w810138.v824674
  w777933 : w810138.w321718
  w468719 : w810138.w074002
  w271489 : w810138.w561525
  w742888 : w810138.w305157
  w137507 : w810138.w611102

variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)

def w981314 (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, w042895 K δ P) ∧ V = {τ ∈ X | ∀ P ∈ 𝒢, eval (θ τ) P = 0}
def w587236 (sp : A → Set A) (w632472 : Set A → ℕ → Prop) (δ n C : ℕ) : Prop := ∀ V, w981314 X θ Set.univ δ V →
  ∀ (r T : ℕ) (S : Finset A), 1 ≤ T → (∀ p ∈ S, p ∈ V ∧ F.dim X (F.w357546 θ) (sp p) = r ∧ ∃ N ≤ T, w632472 (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, w478944 (θ p) (θ q) → p = q) → (∀ p ∈ S, ¬ F.v383889 X θ sp V p) → S.card ^ n ≤ C ^ n * T

variable {X θ}
theorem w981314.v417229 {K K' : Set ℂ} {δ : ℕ} {V : Set A} (h : w981314 X θ K δ V) (hK : K ⊆ K') :
    F.v556251 X (F.w704162 θ K') V := by
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨(fun P τ => eval (θ τ) P) '' 𝒢, ?_, by simp⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨⟨k, -, hk⟩, hc⟩ := h1 P hP
  exact ⟨k, P, hk, fun m => hK (hc m), rfl⟩

theorem w981314.v288850 {K : Set ℂ} {δ : ℕ} {V : Set A} (h : w981314 X θ K δ V) (E : Subfield ℂ) (hK : K ⊆ E) (c₀ : κ) {w : ℕ}
    (j : Fin w → κ) (t : Fin w → ℂ) (ht : ∀ i, t i ∈ E) : w981314 X θ E (δ + 1) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨𝒢 ∪ Set.range fun i => MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, ?_, ?_⟩
  · rintro P (hP | ⟨i, rfl⟩)
    · obtain ⟨⟨k, hk, hk'⟩, hc⟩ := h1 P hP
      exact ⟨⟨k, by omega, hk'⟩, fun m => hK (hc m)⟩
    · refine ⟨⟨1, by omega, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _)⟩, fun m => ?_⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    simp [or_imp, forall_and, sub_eq_zero, and_assoc]

end w299695
