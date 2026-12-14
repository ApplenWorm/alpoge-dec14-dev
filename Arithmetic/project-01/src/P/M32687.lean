import P.M26042

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem v553281 {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (y i) = y i) {b : Ω}
    (hb : IsIntegral (Algebra.adjoin k (Set.range y)) b) : IsIntegral (Algebra.adjoin k (Set.range y)) (τ b) := by
  have hfix : ∀ a : Algebra.adjoin k (Set.range y), τ a = a := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction (p := fun a _ => τ a = a) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact h i
    · intro r; exact τ.commutes r
    · intro a b _ _ h1 h2; rw [map_add, h1, h2]
    · intro a b _ _ h1 h2; rw [map_mul, h1, h2]
  let τ' : Ω →ₐ[Algebra.adjoin k (Set.range y)] Ω := { (τ : Ω →+* Ω) with commutes' := hfix }
  exact hb.map τ'

def w967193 (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {τ | (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1}
  one_mem' := ⟨fun _ => rfl, fun b _ => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i => by rw [AlgEquiv.mul_apply, h3, h1], fun b hb => ?_⟩
    have : (σ * τ) b - b = (σ (τ b) - τ b) + (τ b - b) := by rw [AlgEquiv.mul_apply]; ring
    rw [this]
    exact O.valuation.map_add_lt (h2 _ (v553281 h3 hb)) (h4 b hb)
  inv_mem' := by
    rintro τ ⟨h1, h2⟩
    have h3 : ∀ i, τ⁻¹ (y i) = y i := fun i => by
      conv_lhs => rw [← h1 i]
      exact τ.symm_apply_apply _
    refine ⟨h3, fun b hb => ?_⟩
    have := h2 _ (v553281 h3 hb)
    rw [show τ (τ⁻¹ b) = b from τ.apply_symm_apply b] at this
    rwa [Valuation.map_sub_swap]

theorem w932650 {O : ValuationSubring Ω} {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} : τ ∈ w967193 k O y ↔ (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1 := Iff.rfl

def w744024 (O : ValuationSubring Ω) (Ψ : IntermediateField k Ω) (x : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι Ψ, (∀ α, (P.coeff α : Ω) ∈ O) → O.valuation (aeval x P) < 1 →
    ∀ α, O.valuation (P.coeff α : Ω) < 1

namespace w593071
variable (S : w593071 k)
def v749107 (y : S.ι → Ω) : Fin S.n → Ω := fun i => y (.inl i)
def w581013 (y y' : S.ι → Ω) (D : Ideal S.R) : Prop := ∀ (O : ValuationSubring Ω) (D' : Ideal S.R), S.v445937 D' → D' ≤ D →
  w082618 O y D' → ∀ a ∈ S.w397363 y', ∃ (r : ℕ) (b : Ω), b ∈ S.w397363 y ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b
end w593071

def w037450 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : w593071 k) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω) (l : ℕ), S.v893965 y → Algebra.IsAlgebraic (S.w397363 y) Ω → Over k O → (∀ i, y i ∈ O) →
  S.w305471 O l y = {w | ∃ τ ∈ w967193 k O (S.v987712^[l] y), w = τ ∘ y}

def w312302 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : w593071 k), S.w733139 → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D : Ideal S.R) (l : ℕ),
  S.v893965 y → Algebra.IsAlgebraic (S.w397363 y) Ω → S.w662836 y' → S.v987712^[l] y' = S.v987712^[l] y → w082618 O y D → Δ ∉ D → S.w581013 y y' D →
  ∀ τ ∈ w967193 k O y, τ ∘ y' = y'

def w765769 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : w593071 k), S.w733139 → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D D' : Ideal S.R)
  (l e e' : ℕ), S.v893965 y → Algebra.IsAlgebraic (S.w397363 y) Ω → S.w662836 y' → S.v987712^[l] y' = S.v987712^[l] y → w082618 O y D →
  w082618 O y' D' → Δ ∉ D → Δ ∉ D' → S.w581013 y y' D → S.w581013 y' y D' → S.Loc l D e → S.Loc l D' e' → e = e'

def w741524 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : w593071 k), S.w733139 → ∀ g ∉ S.I, ∃ g' ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (G : Subgroup (Ω ≃ₐ[k] Ω)) (m : ℕ)
  (P : Ideal S.R) (h : S.R), S.v893965 y → Algebra.IsAlgebraic (S.w397363 y) Ω →
  (∀ σ ∈ G, ∃ l, S.v987712^[l] (σ ∘ y) = S.v987712^[l] y) → v159054 (fixedField G) (Set.range y) = m →
  P.IsPrime → S.I ≤ P → g' ∉ P →
  (∀ (i : ℕ) (O : ValuationSubring Ω) (D : Ideal S.R), w082618 O y D → S.push^[i] D = P → g ∉ D →
    (∀ σ ∈ G, O.valuation (aeval (S.v987712^[i] (σ ∘ y)) h) < 1 ∧ S.w581013 y (σ ∘ y) D) ∧
    ∃ (O' : ValuationSubring Ω) (w : Fin m → S.R), (∀ a ∈ fixedField G, a ∈ O' ↔ a ∈ O) ∧ (∀ j, y j ∈ O') ∧
      O'.valuation (aeval (S.v987712^[i] y) h) = 1 ∧ w744024 O' (fixedField G) fun a => aeval y (w a)) → False

end
end w955610
