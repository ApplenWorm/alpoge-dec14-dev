import P.M99013

set_option autoImplicit false
noncomputable section
namespace w837530
open Matrix w581521 w175273

variable {n : ℕ}

def w384056 (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : w194980 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def v721114 (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ w384056 s D.w ∧ D.u ≤ Submodule.span ℚ {x ∈ D.u | w384056 s x}

def v185394 (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, w175273.w323984 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, w175273.w323984 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def w281062 (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → w175273.w196953 D μ₀ → ℂ),
    (∀ χ ∈ s, w384056 δ χ ∧ w175273.w232148 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, w175273.w012146 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def v468098 (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop := w228282.v556251 (w175273.v202846 D μ₀) (w281062 D μ₀ Γ δ) V

def w348806 (V W : Set (Fin n → ℂ)) : Prop := w228282.w061664 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) (w175273.w733592 D μ₀ Γ) V W

def v005280 (W Z : Set (Fin n → ℂ)) : Prop := Maximal (fun Y => w228282.w989219 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) Y ∧ Y ⊆ Z) W

def w931419 (C : ℕ → ℕ) : Prop := ∀ V, w228282.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) V → (∃ δ, v468098 D μ₀ Γ δ V) ∧
  ∀ δ, v468098 D μ₀ Γ δ V → {W | w348806 D μ₀ Γ V W}.Finite ∧ {W | w348806 D μ₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, w348806 D μ₀ Γ V W → ∃ Z, v468098 D μ₀ Γ (C δ) Z ∧ v005280 D μ₀ Γ W Z

def w237394 : Prop := ∀ (n : ℕ) (D : w194980 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ w175273.w715738 D → v721114 D s → v185394 D μ₀ Γ s → w931419 D μ₀ Γ fun δ => ack 26 (δ + s + 1)

def w392218 : Prop := ∀ (n : ℕ) (D : w194980 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ w175273.w715738 D → v721114 D s → v185394 D μ₀ Γ s →
    (∀ x ∈ w779923 D.L D.w ℚ 0, (∀ v ∈ w779923 D.L D.w ℚ 1 ∪ w779923 D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
      w931419 D μ₀ Γ fun δ => ack 14 (δ + s + 1)

def w324661 : Prop := ∀ (n : ℕ) (D : w194980 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
  μ₀ ∈ w175273.w715738 D → w175273.v724242 D μ₀ Γ → ∃ C, w931419 D μ₀ Γ C

end w837530
