module
public import P.M01398

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

noncomputable def w177084 (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h2 := congrArg Complex.im h
    have h1 := congrArg Complex.re h
    simp only [Complex.real_smul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      coe_re, Complex.ofReal_im, coe_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at h1 h2
    have ht : t = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 τ.im_pos.ne'
    subst ht
    simpa using h1

noncomputable def w030968 (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (((v 0).val : ℂ) - ((v 1).val : ℂ) * τ) / p

noncomputable def w235363 (τ : ℍ) : ℂ := 12 * (w177084 τ).g₂

noncomputable def w325411 (τ : ℍ) : ℂ := 216 * (w177084 τ).g₃

noncomputable def w062041 (τ : ℍ) : ℂ := (w235363 τ ^ 3 - w325411 τ ^ 2) / 1728

noncomputable def w383786 (τ : ℍ) : ℂ := w235363 τ ^ 3 / w062041 τ

noncomputable def w102959 (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (w177084 τ).weierstrassP (w030968 p v τ)

noncomputable def w709496 (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  match k with
  | 0 => w235363 τ * w325411 τ * w102959 p v τ / w062041 τ
  | 1 => w235363 τ ^ 2 * w102959 p v τ ^ 2 / w062041 τ
  | 2 => w325411 τ * w102959 p v τ ^ 3 / w062041 τ

def w258430 (k : Fin 3) (p : ℕ) : ℕ := (12 * p) ^ (k.val + 1)

noncomputable def w996617 (p : ℕ) [NeZero p] : ℂ := ZMod.stdAddChar (1 : ZMod p)

noncomputable def w579167 (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (w102959 p a τ - w102959 p b τ) ^ 12 / w062041 τ ^ 2

def w871048 : Prop :=
  (∀ z : ℂ, ∃ τ : ℍ, w949631 τ = z) ∧ ∀ τ₁ τ₂ : ℍ, w949631 τ₁ = w949631 τ₂ ↔ ∃ g : SL(2, ℤ), g • τ₁ = τ₂

def w828645 : Prop :=
  ∀ τ₀ : ℍ, analyticOrderAt (fun z : ℂ => w949631 (ofComplex z) - w949631 τ₀) (τ₀ : ℂ) =
    if w949631 τ₀ = 0 then 3 else if w949631 τ₀ = 1728 then 2 else 1

def w303052 : Prop :=
  ∀ τ ∈ ModularGroup.fd, |log⁺ ‖w949631 τ‖ - 2 * π * τ.im| ≤ 100

def w207341 : Prop := ∀ τ : ℍ, w383786 τ = w949631 τ

def w341627 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = w709496 k p v τ

def w032589 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ w012249 p) ∧
      w935909 p p (fun τ => w258430 k p * w709496 k p v τ) β

def w673922 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → s ≠ 0 → σ (w996617 p) = w996617 p ^ s.val →
    w935909 p p (fun τ => w258430 k p * w709496 k p v τ) β →
    w935909 p p (fun τ => w258430 k p * w709496 k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def w964972 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (τ : ℍ),
    w709496 0 p v τ ^ 2 = (w949631 τ - 1728) * w709496 1 p v τ ∧
      w709496 0 p v τ ^ 3 = w949631 τ * (w949631 τ - 1728) * w709496 2 p v τ

def w786731 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, w102959 p a τ ≠ w102959 p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ w012249 p ∧ β' n ∈ w012249 p) ∧
      w935909 p A (fun τ => p ^ m * w579167 p a b τ) β ∧
      w935909 p A (fun τ => p ^ m / w579167 p a b τ) β'

open Classical in
def w039463 : Prop :=
  ∀ (A : Subring ℂ) (ι : Type) [Fintype ι] [MulAction SL(2, ℤ) ι] (n N : ℕ) (f : ι → ℍ → ℂ), 0 < n →
    (∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ A) ∧ w935909 n N (f a) β) →
    (∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) →
    ∃ H : MvPolynomial (Option ι) (Polynomial A), ∀ τ : ℍ,
      ∏ e ∈ Finset.univ.filter (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
        (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (w949631 τ)) H

def w198060 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 7 ≤ p → μ.card ≤ 6 →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def w210971 : Prop :=
  ∀ (K : Type) [Field K] (v : Valuation K ℝ≥0) (μ₀ : ℕ) (e : Fin 2 → ℕ) (x₀ x : Fin 2 → K)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (y : K), (∀ k, 0 < e k) → Q.Monic →
    (∀ k, v (x₀ k) ≤ 1 ∧ v (x k) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), v ((MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m ≠ 0 →
        (Q.natDegree - i) * μ₀ ≤ e 0 * m 0 + e 1 * m 1) →
    (Q.map (MvPolynomial.eval x)).eval y = 0 →
      v y ≤ (⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k)) ^ μ₀

def w893473 (l : ℕ) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(l : ℤ), 0; 0, 1]
  | some k => !![1, (k.val : ℤ); 0, (l : ℤ)]

noncomputable def w932128 (l : ℕ) (k : Option (Fin l)) (τ : ℍ) : ℍ :=
  ofComplex (match k with
    | none => (l : ℂ) * τ
    | some k => ((τ : ℂ) + k.val) / l)

noncomputable def w437322 (k : Fin 3) (p l : ℕ) [NeZero p] (τ : ℍ) :
    MvPolynomial (Option (Fin 2 → ZMod p)) ℂ :=
  let Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun a σ => w258430 k p * w709496 k p a σ
  let s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0
  (∏ B : Option (Fin l), (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) *
    MvPolynomial.C (Ξ (((w893473 l B).map ((↑) : ℤ → ZMod p)).mulVec a) (w932128 l B τ)))) -
  (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) * MvPolynomial.C (Ξ a τ ^ l)) *
  (MvPolynomial.X none ^ l - ∑ a ∈ s, MvPolynomial.X (some a) ^ l *
    MvPolynomial.C (Ξ ((l : ZMod p) • a) τ))

def w079657 : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact p.Prime], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), w437322 k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (w437322 k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ w012249 p, β n = l * c) ∧
      w935909 p A (fun τ => (w437322 k p l (g • τ)).coeff m) β

def w066765 : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ w935909 1 1 w949631 fun n => (c n : ℂ)

def w842261 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    w102959 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * w102959 p v τ

def w579688 : Prop :=
  ∀ τ : ℍ, Nat.card {g : SL(2, ℤ) // g • τ = τ} =
    2 * (if w949631 τ = 0 then 3 else if w949631 τ = 1728 then 2 else 1)

def w323510 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      w935909 p p (fun τ => w258430 0 p * w709496 0 p ![s, -1] τ) β →
      w935909 p p (fun τ => w258430 0 p * w709496 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (w996617 p ^ s.val - w996617 p ^ s'.val)

end w387988
