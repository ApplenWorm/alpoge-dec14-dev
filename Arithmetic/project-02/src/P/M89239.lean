module
public import P.M59692

@[expose] public section

noncomputable section
namespace w387988.w430892.w766761
open MvPolynomial

variable {E : Type} [Field E] (O : ValuationSubring E)

private lemma w647588 {γ : O.ValueGroup} {a b c d : E} (hac : O.valuation (a - c) ≤ γ)
    (w700477 : O.valuation (b - d) ≤ γ) (hb : O.valuation b ≤ 1) (hc : O.valuation c ≤ 1) :
    O.valuation (a * b - c * d) ≤ γ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine O.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hac hb
  · simpa using mul_le_mul' hc w700477

private lemma w314053 (a₁₁ a₁₀ w148044 w762751 b₁₁ w393579 w260454 w966695 : E) :
    a₁₁ * b₁₁ - a₁₀ * w393579 - w148044 * w260454 + w762751 * w966695 = (a₁₁ - a₁₀ - w148044 + w762751) * b₁₁ +
      (a₁₀ - w762751) * (b₁₁ - w393579) + (w148044 - w762751) * (b₁₁ - w260454) + w762751 * (b₁₁ - w393579 - w260454 + w966695) := by
  ring

private lemma w050723 {γ γ' : O.ValueGroup} {m a b c d b₁₁ : E}
    (hm : O.valuation m ≤ γ * γ') (w878478 : O.valuation b₁₁ ≤ 1) (ha : O.valuation a ≤ γ) (hb : O.valuation b ≤ γ')
    (hc : O.valuation c ≤ γ') (hd : O.valuation d ≤ γ) :
    O.valuation (m * b₁₁ + a * b + c * d) ≤ γ * γ' := by
  refine O.valuation.map_add_le (O.valuation.map_add_le ?_ ?_) ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hm w878478
  · exact mul_le_mul' ha hb
  · rw [mul_comm γ]; exact mul_le_mul' hc hd

def w398655 (γ γ' : O.ValueGroup) : Subring (E × E × E × E) where
  carrier := {a | a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
    O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
    O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
    O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ'}
  mul_mem' := by
    rintro ⟨a₁₁, a₁₀, w148044, w762751⟩ ⟨b₁₁, w393579, w260454, w966695⟩ ⟨ha₁, ha₂, ha₃, w350645, w043861, w720244, w449426, w678812, w656237⟩
      ⟨hb₁, hb₂, w877967, w207071, w728371, w788767, w490603, w960011, w296046⟩
    dsimp only at *
    simp only [← O.valuation_le_one_iff] at ha₁ ha₂ ha₃ w350645 hb₁ hb₂ w877967 w207071
    simp only [Prod.mk_mul_mk, Set.mem_setOf_eq, ← O.valuation_le_one_iff, map_mul]
    refine ⟨mul_le_one' ha₁ hb₁, mul_le_one' ha₂ hb₂, mul_le_one' ha₃ w877967, mul_le_one' w350645 w207071,
      w647588 O w043861 w728371 hb₁ ha₃, w647588 O w720244 w788767 hb₂ w350645,
      w647588 O w449426 w490603 hb₁ ha₂, w647588 O w678812 w960011 w877967 w350645, ?_⟩
    rw [w314053]
    refine O.valuation.map_add_le (w050723 O w656237 hb₁ w720244 w490603 w678812 w728371) ?_
    rw [map_mul]
    simpa using mul_le_mul' w350645 w296046
  one_mem' := by simp
  add_mem' := by
    rintro ⟨a₁₁, a₁₀, w148044, w762751⟩ ⟨b₁₁, w393579, w260454, w966695⟩ ⟨ha₁, ha₂, ha₃, w350645, w043861, w720244, w449426, w678812, w656237⟩
      ⟨hb₁, hb₂, w877967, w207071, w728371, w788767, w490603, w960011, w296046⟩
    dsimp only at *
    simp only [Prod.mk_add_mk, Set.mem_setOf_eq]
    refine ⟨add_mem ha₁ hb₁, add_mem ha₂ hb₂, add_mem ha₃ w877967, add_mem w350645 w207071, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le w043861 w728371
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le w720244 w788767
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le w449426 w490603
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le w678812 w960011
    · rw [show a₁₁ + b₁₁ - (a₁₀ + w393579) - (w148044 + w260454) + (w762751 + w966695) =
        (a₁₁ - a₁₀ - w148044 + w762751) + (b₁₁ - w393579 - w260454 + w966695) by ring]
      exact O.valuation.map_add_le w656237 w296046
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨a₁₁, a₁₀, w148044, w762751⟩ ⟨ha₁, ha₂, ha₃, w350645, w043861, w720244, w449426, w678812, w656237⟩
    dsimp only at *
    simp only [Prod.neg_mk, Set.mem_setOf_eq]
    refine ⟨neg_mem ha₁, neg_mem ha₂, neg_mem ha₃, neg_mem w350645, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rw [show -a₁₁ - -a₁₀ - -w148044 + -w762751 = -(a₁₁ - a₁₀ - w148044 + w762751) by ring, Valuation.map_neg]
      exact w656237

private lemma w411981 {γ γ' : O.ValueGroup} {a : E × E × E × E} :
    a ∈ w398655 O γ γ' ↔ a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
      O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
      O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
      O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ' :=
  Iff.rfl

variable {O}

theorem w856719 {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ w398655 O γ γ') (h : O.valuation a.2.2.2 = 1) :
    O.valuation a.1 = 1 ∧ O.valuation a.2.1 = 1 ∧ O.valuation a.2.2.1 = 1 := by
  obtain ⟨-, -, -, -, h₅, h₆, -, h₈, -⟩ := ha
  have h₃ : O.valuation a.2.2.1 = 1 :=
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₈.trans_lt hγ')
  exact ⟨h₃ ▸ Valuation.map_eq_of_sub_lt _ (h₃ ▸ h₅.trans_lt hγ),
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₆.trans_lt hγ), h₃⟩

private lemma w946411 {p q : E} (hp : O.valuation p = 1) (hq : O.valuation q = 1) :
    O.valuation (p⁻¹ - q⁻¹) = O.valuation (p - q) := by
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  have w190203 : q ≠ 0 := fun h0 => by simp [h0] at hq
  rw [inv_sub_inv' hp0 w190203, map_mul, map_mul, map_inv₀, map_inv₀, hp, hq, Valuation.map_sub_swap]
  simp

theorem w376746 {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ w398655 O γ γ') (h : O.valuation a.2.2.2 = 1) :
    a⁻¹ ∈ w398655 O γ γ' := by
  obtain ⟨h₁₁, h₁₀, h₀₁⟩ := w856719 hγ hγ' ha h
  obtain ⟨a₁₁, a₁₀, w148044, w762751⟩ := a
  obtain ⟨-, -, -, -, w043861, w720244, w449426, w678812, w656237⟩ := ha
  dsimp only at h h₁₁ h₁₀ h₀₁ w043861 w720244 w449426 w678812 w656237
  have hu : ∀ {p : E}, O.valuation p = 1 → p * p⁻¹ = 1 := fun hp =>
    mul_inv_cancel₀ fun h0 => by simp [h0] at hp
  have w728371 := (w946411 h₁₁ h₀₁).trans_le w043861
  have w788767 := (w946411 h₁₀ h).trans_le w720244
  have w490603 := (w946411 h₁₁ h₁₀).trans_le w449426
  have w960011 := (w946411 h₀₁ h).trans_le w678812
  have hinv : ∀ {p : E}, O.valuation p = 1 → O.valuation p⁻¹ ≤ 1 := fun hp => by simp [map_inv₀, hp]
  simp only [Prod.inv_mk]
  refine ⟨(O.valuation_le_one_iff _).1 (hinv h₁₁), (O.valuation_le_one_iff _).1 (hinv h₁₀),
    (O.valuation_le_one_iff _).1 (hinv h₀₁), (O.valuation_le_one_iff _).1 (hinv h), w728371, w788767, w490603, w960011, ?_⟩
  have key : w762751 * (a₁₁⁻¹ - a₁₀⁻¹ - w148044⁻¹ + w762751⁻¹) = -((a₁₁ - a₁₀ - w148044 + w762751) * a₁₁⁻¹ +
      (a₁₀ - w762751) * (a₁₁⁻¹ - a₁₀⁻¹) + (w148044 - w762751) * (a₁₁⁻¹ - w148044⁻¹)) := by
    linear_combination hu h₁₁ - hu h₁₀ - hu h₀₁ + hu h
  have w107972 := congrArg O.valuation key
  rw [map_mul, h, one_mul, Valuation.map_neg] at w107972
  rw [w107972]
  exact w050723 O w656237 (hinv h₁₁) w720244 w490603 w678812 w728371

theorem w996070 {k σ : Type} [CommRing k] [Algebra k E] (P : MvPolynomial (σ ⊕ σ) k)
    (hP : ∀ α, algebraMap k E (P.coeff α) ∈ O) {γ γ' : O.ValueGroup} {x x₀ y y₀ : σ → E} (hx : ∀ i, x i ∈ O)
    (hx₀ : ∀ i, x₀ i ∈ O) (hy : ∀ i, y i ∈ O) (hy₀ : ∀ i, y₀ i ∈ O) (hxx : ∀ i, O.valuation (x i - x₀ i) ≤ γ)
    (w315725 : ∀ i, O.valuation (y i - y₀ i) ≤ γ') :
    (aeval (Sum.elim x y) P, aeval (Sum.elim x y₀) P, aeval (Sum.elim x₀ y) P, aeval (Sum.elim x₀ y₀) P) ∈
      w398655 O γ γ' := by
  let φ := (aeval (Sum.elim x y)).prod ((aeval (Sum.elim x y₀)).prod
    ((aeval (Sum.elim x₀ y)).prod (aeval (R := k) (Sum.elim x₀ y₀))))
  change φ P ∈ _
  rw [aeval_unique φ, aeval_def, eval₂_eq]
  refine Subring.sum_mem _ fun α _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · simp [w411981, Prod.algebraMap_apply, hP α]
  · rcases i with i | i
    · simp [w411981, φ, hx i, hx₀ i, hxx i]
    · simp [w411981, φ, hy i, hy₀ i, w315725 i]

end w387988.w430892.w766761
