import Mathlib
import P.M22590
import P.M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I

open Metric
open scoped MatrixGroups

noncomputable section

def w449642 (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ => v017302

def w040099 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : w558414 n) : ℂ → Fin n → ℂ :=
  fun u => v089970 γ (P.β u)

def w650034 {n : ℕ} (C : w569116 n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∃ (γ : Fin n → SL(2, ℤ)) (P : w558414 n), Over P C ∧ α = w040099 γ P

def w767388 {n : ℕ} (α0 : w558414 n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (w449642 n) →
    ((∀ u ∈ v017302, F (α u) = 0) ↔ ∀ u ∈ v017302, F (α0.β u) = 0)

def w975850 {n : ℕ} (α0 : w558414 n) (γ : Fin n → SL(2, ℤ)) : Prop :=
  ∀ α : ℂ → Fin n → ℂ, w767388 α0 α → w767388 α0 (fun u => v089970 γ (α u))

structure v232698 (n : ℕ) where
  C : w569116 n
  α0 : w558414 n
  S0 : Finset (Fin n)
  w257393 : Over α0 C
  w532411 : S0.Nonempty
  w933410 : S0 ⊆ C.S

def w102945 : Prop :=
  ∀ (n : ℕ) (C : w569116 n) (α0 : w558414 n) (α α' : ℂ → Fin n → ℂ), w650034 C α → w650034 C α' →
    ¬ (α '' v017302 ∩ α' '' v017302).Countable → (w767388 α0 α ↔ w767388 α0 α')

def w375763 : Prop :=
  ∀ (n : ℕ) (C : w569116 n) (α : ℂ → Fin n → ℂ), w650034 C α → C.S.Nonempty →
    ∀ z : Fin n → ℂ, {u | u ∈ v017302 ∧ α u = z}.Countable

def w974180 : Prop :=
  ∀ (n : ℕ) (C : w569116 n) (α0 : w558414 n) (α : ℂ → Fin n → ℂ), C.S.Nonempty → w650034 C α →
    w767388 α0 α → ∀ (ι : Type) [Countable ι] (A : ι → ℂ → Fin n → ℂ), (∀ m, w650034 C (A m)) →
      ∀ (W : Set (Fin n → ℂ)) (O : Set ℂ) (pick : ℂ → ι), W.Countable → O ⊆ v017302 →
        (∀ u ∈ O, α u ∉ W → ∃ v ∈ v017302, A (pick u) v = α u) →
          {u | u ∈ O ∧ (α u ∈ W ∨ ¬ w767388 α0 (A (pick u)))}.Countable

def w837648 : Prop :=
  ∀ (n : ℕ) (α0 : w558414 n) (γ : Fin n → SL(2, ℤ)) (α : ℂ → Fin n → ℂ),
    w767388 α0 α → w767388 α0 (fun u => v089970 γ (α u)) → w975850 α0 γ

def w432922 : Prop :=
  ∀ (n : ℕ) (α0 : w558414 n) (γ : Fin n → SL(2, ℤ)) (P : w558414 n),
    w767388 α0 (w040099 γ P) →
      w767388 α0 (w040099 (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P)

def w932084 : Prop :=
  ∀ (n : ℕ) (X : v232698 n) (i : Fin n), i ∈ X.C.S →
    v017302 ⊆ closure (⋃ (α : ℂ → Fin n → ℂ) (_ : w650034 X.C α ∧ w767388 X.α0 α), (fun u => α u i) '' v017302)

def w059037 (p r : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * r 1 - p 1 * r 0, 2 * (p 0 * r 2 - p 2 * r 0), p 1 * r 2 - p 2 * r 1]

def w399996 (p : Fin 3 → ℚ) : Polynomial ℚ :=
  Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X + Polynomial.C (p 2) * Polynomial.X ^ 2

def w669254 {σ : Type} (p : Fin 3 → ℚ) (k : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.C (p 0 : ℂ) + MvPolynomial.C (p 1 : ℂ) * MvPolynomial.X k +
    MvPolynomial.C (p 2 : ℂ) * MvPolynomial.X k ^ 2

def w107538 {σ : Type} (ξ : σ → Fin 3 → ℚ) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => w669254 (ξ k) k

def w415667 {σ : Type} (ξ w005195 : σ → Fin 3 → ℚ) : σ → Fin 3 → ℚ := fun k => w059037 (ξ k) (w005195 k)

def w235974 {n : ℕ} (α0 : w558414 n) (S0 : Finset (Fin n)) : Set (MvPolynomial S0 ℂ) :=
  {Q | ∀ u ∈ v017302, MvPolynomial.eval (fun k : S0 => α0.β u k) Q = 0}

def w028683 {n : ℕ} (α0 : w558414 n) (S0 : Finset (Fin n)) : Set (S0 → Fin 3 → ℚ) :=
  {ξ | ∀ Q ∈ w235974 α0 S0, w107538 ξ Q ∈ w235974 α0 S0}

def v728589 (a c : ℚ) : Fin 3 → ℚ := ![a ^ 2, -2 * a * c, c ^ 2]

def w162896 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : w558414 n) (S0 : Finset (Fin n)) :
    S0 → Fin 3 → ℚ :=
  fun k => (P.e k : ℚ) • v728589 (γ k 0 0 : ℚ) (γ k 1 0 : ℚ)

def w356825 : Prop :=
  ∀ (σ : Type) (ξ w005195 : σ → Fin 3 → ℚ), w107538 (w415667 ξ w005195) = ⁅w107538 ξ, w107538 w005195⁆

def w318190 : Prop :=
  ∀ (n : ℕ) (α0 : w558414 n) (S0 : Finset (Fin n)),
    0 ∈ w028683 α0 S0 ∧ (∀ ξ ∈ w028683 α0 S0, ∀ w005195 ∈ w028683 α0 S0, ξ + w005195 ∈ w028683 α0 S0) ∧
      (∀ q : ℚ, ∀ ξ ∈ w028683 α0 S0, q • ξ ∈ w028683 α0 S0) ∧
        ∀ ξ ∈ w028683 α0 S0, ∀ w005195 ∈ w028683 α0 S0, w415667 ξ w005195 ∈ w028683 α0 S0

def w124080 : Prop :=
  ∀ (n : ℕ) (X : v232698 n) (γ : Fin n → SL(2, ℤ)) (P : w558414 n), Over P X.C →
    w767388 X.α0 (w040099 γ P) → w162896 γ P X.S0 ∈ w028683 X.α0 X.S0

def w932197 : Prop :=
  ∀ (n : ℕ) (X : v232698 n) (i : Fin n) (hi : i ∈ X.S0),
    (∃ (γ : Fin n → SL(2, ℤ)) (P : w558414 n), Over P X.C ∧ w767388 X.α0 (w040099 γ P) ∧
      ∃ e : ℚ, 0 < e ∧ w162896 γ P X.S0 ⟨i, hi⟩ = ![e, 0, 0]) ∧
    (∃ (γ : Fin n → SL(2, ℤ)) (P : w558414 n), Over P X.C ∧ w767388 X.α0 (w040099 γ P) ∧
      ∃ e : ℚ, 0 < e ∧ w162896 γ P X.S0 ⟨i, hi⟩ = ![0, 0, e])

def w480686 {n : ℕ} (X : v232698 n) : Prop :=
  ∀ (i : Fin n) (hi : i ∈ X.S0) (p : Fin 3 → ℚ), ∃ ξ ∈ w028683 X.α0 X.S0, ξ ⟨i, hi⟩ = p

def w835492 : Prop := ∀ (n : ℕ) (X : v232698 n), w480686 X

def w310180 : Prop :=
  ∀ J : Submodule ℚ (Fin 3 → ℚ), (∀ r : Fin 3 → ℚ, ∀ p ∈ J, w059037 r p ∈ J) → J ≠ ⊥ → J = ⊤

def w539731 : Prop :=
  ∀ (n : ℕ) (X : v232698 n), w480686 X →
    (∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ w028683 X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0) →
    Indep X.α0 X.S0

def w691054 : Prop :=
  ∀ (n : ℕ) (X : v232698 n), w480686 X →
    ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      (∀ ξ ∈ w028683 X.α0 X.S0, ξ ⟨i, hi⟩ = 0 → ξ ⟨k, hk⟩ = 0) →
        ∃ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r)) ∧
          ∀ ξ ∈ w028683 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)

def w271316 (a c a' c' : ℚ) : Fin 3 → ℚ := ![a * a', -(a * c' + c * a'), c * c']

def w676125 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => ∑ m : Fin 3, p m * ((θ (Pi.single m 1) j : ℚ) : ℂ)

def w108810 (p : Fin 3 → ℂ) (w : ℂ) : ℂ := p 0 + p 1 * w + p 2 * w ^ 2

def w760293 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ :=
  w108810 (w676125 θ ![z ^ 2, -2 * z, 1]) w

def w988920 (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)

def w389865 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ := w760293 θ z w ^ 6 * w988920 z * w988920 w

def push (g : SL(2, ℤ)) (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * (g 0 0 : ℚ) ^ 2 - p 1 * (g 0 0 : ℚ) * (g 0 1 : ℚ) + p 2 * (g 0 1 : ℚ) ^ 2,
    -2 * p 0 * (g 0 0 : ℚ) * (g 1 0 : ℚ) + p 1 * ((g 0 0 : ℚ) * (g 1 1 : ℚ) + (g 0 1 : ℚ) * (g 1 0 : ℚ))
      - 2 * p 2 * (g 0 1 : ℚ) * (g 1 1 : ℚ),
    p 0 * (g 1 0 : ℚ) ^ 2 - p 1 * (g 1 0 : ℚ) * (g 1 1 : ℚ) + p 2 * (g 1 1 : ℚ) ^ 2]

def w815353 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • v728589 a c → θ ![0, 0, 1] = mu • v728589 a' c' →
        lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
          θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • w271316 a c a' c'

def w151036 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • v728589 a c → θ ![0, 0, 1] = mu • v728589 a' c' →
        ∀ z w : ℂ, w760293 θ z w =
          (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
            z * ((a : ℂ) - (c : ℂ) * w)) ^ 2

def w503236 : Prop :=
  (∀ (g : SL(2, ℤ)) (p r : Fin 3 → ℚ), push g (w059037 p r) = w059037 (push g p) (push g r)) ∧
    (∀ (g h : SL(2, ℤ)) (p : Fin 3 → ℚ), push (g * h) p = push g (push h p)) ∧
      (∀ p : Fin 3 → ℚ, push 1 p = p) ∧
        ∀ (n : ℕ) (γ' γ : Fin n → SL(2, ℤ)) (P : w558414 n) (S0 : Finset (Fin n)) (k : S0),
          push (γ' k) (w162896 γ P S0 k) = w162896 (γ' * γ) P S0 k

def w689812 : Prop :=
  ∀ (n : ℕ) (X : v232698 n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r)) →
      (∀ ξ ∈ w028683 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ γ : Fin n → SL(2, ℤ), w975850 X.α0 γ →
          ∀ p : Fin 3 → ℚ, θ (push (γ i) p) = push (γ k) (θ p)

def w318365 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ)),
    (∀ p, θ (push g p) = push h (θ p)) →
      ∀ z ∈ v017302, ∀ w ∈ v017302, w389865 θ (w091073 g z) (w091073 h w) = w389865 θ z w

def w176746 : Prop :=
  ∀ (n : ℕ) (X : v232698 n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r)) →
      (∀ ξ ∈ w028683 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ u ∈ v017302, w389865 θ (X.α0.β u i) (X.α0.β u k) = 0

def w468798 : Prop :=
  ∀ (n : ℕ) (C : w569116 n) (α0 : w558414 n) (S0 : Finset (Fin n)), Over α0 C → S0.Nonempty →
    S0 ⊆ C.S →
      Indep α0 S0 ∨ ∃ i ∈ S0, ∃ k ∈ S0, i ≠ k ∧
        ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ u ∈ v017302, w626052 g (α0.β u k) (α0.β u i)

def w247500 : Prop := w468798

def w979170 : Prop :=
  (w102945 ∧ w375763 ∧ w974180 ∧ w837648 ∧ w432922) ∧ w932084 ∧ (w356825 ∧ w318190 ∧ w124080 ∧ w932197 ∧ w835492) ∧ (w310180 ∧ w539731 ∧ w691054) ∧
    (w815353 ∧ w151036 ∧ w503236 ∧ w689812 ∧ w318365) ∧ w176746 ∧ w247500

def w899610 : Prop := w099071.P.w585370 → w099071.P.w710860 → w099071.P.w239012 → w099071.P.w210908 → w979170

theorem w523531 (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    w091073 g (τ : ℂ) = ((g • τ : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [w091073]

theorem w558061 {n : ℕ} (α0 : w558414 n) : w767388 α0 α0.β := fun _ _ => Iff.rfl

theorem w242948 {n : ℕ} (P : w558414 n) : w040099 1 P = P.β := by
  funext u k
  simp [w040099, v089970, w091073]

theorem w556818 {n : ℕ} (C : w569116 n) (P : w558414 n) (h : Over P C) : w650034 C P.β :=
  ⟨1, P, h, (w242948 P).symm⟩

theorem w453668 : w059037 ![1, 0, 0] ![0, 0, 1] = ![0, 2, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w415068 : w059037 ![1, 0, 0] ![0, 2, 0] = ![2, 0, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w965260 (p r : Fin 3 → ℚ) :
    w399996 (w059037 p r) = w399996 p * Polynomial.derivative (w399996 r) -
      Polynomial.derivative (w399996 p) * w399996 r := by
  simp only [w399996, w059037, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, map_sub, map_mul, zero_mul, zero_add,
    mul_one, Nat.cast_ofNat, map_ofNat]
  ring

theorem w864259 :
    (∀ p r, (LinearEquiv.refl ℚ (Fin 3 → ℚ)) (w059037 p r) =
      w059037 ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) p) ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) r)) ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![1, 0, 0] = (1 : ℚ) • v728589 1 0 ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![0, 0, 1] = (1 : ℚ) • v728589 0 (-1) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> (ext j; fin_cases j <;> simp [v728589])

def w393397 : w569116 1 where
  G := ∅
  S := Finset.univ
  c := fun _ => 0
  w447370 := fun _ _ => Polynomial.X - Polynomial.C Polynomial.X
  const := fun k hk => absurd (Finset.mem_univ k) hk
  w619004 := fun _ _ _ _ => Polynomial.X_sub_C_ne_zero (Polynomial.X : Polynomial ℂ)
  w016705 := by
    intro i _ k _ x _
    have hik : i = k := Subsingleton.elim i k
    subst hik
    simp [Polynomial.evalEval]
  fibre := by
    intro i _ a
    apply Set.Subsingleton.finite
    intro x hx y hy
    funext j
    have hj : j = i := Subsingleton.elim j i
    subst hj
    rw [hx.2, hy.2]

def w601772 : w558414 1 where
  e := fun _ => 1
  φ := fun _ _ => Complex.I
  B := 1
  w253539 := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  w973946 := one_pos
  w134588 := fun _ _ _ => by simp

theorem w310376 : Over w601772 w393397 := by
  refine ⟨fun u _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk, fun k _ => ?_⟩
  · intro F hF
    exact absurd hF (Finset.notMem_empty F)
  · rintro ⟨z, hz⟩
    have h1 := hz Complex.I (by simp [v017302])
    have h2 := hz (2 * Complex.I) (by simp [v017302])
    simp only [w558414.β, w601772, Nat.cast_one, one_mul] at h1 h2
    apply Complex.I_ne_zero
    linear_combination h2 - h1

def w429170 : v232698 1 where
  C := w393397
  α0 := w601772
  S0 := Finset.univ
  w257393 := w310376
  w532411 := Finset.univ_nonempty
  w933410 := fun x _ => Finset.mem_univ x

theorem w749504 : Nonempty (v232698 1) := ⟨w429170⟩

end

end w099071.I
