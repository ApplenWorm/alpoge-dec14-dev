import P.M18148
import P.M91714

noncomputable section

open MvPolynomial w341306 Matrix

namespace w675311.B

section Defs
variable {N n r m p : ℕ} {k E L J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]

def w037192 (G : J → v288669 N E) (x : Fin N → L) : Prop :=
  w662836 (gen G) (algebraMap E L) x ∧ IntermediateField.adjoin E {w | ∃ i j, w = x i / x j} = ⊤

def w322511 {A T I : Type} [CommRing A] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → v288669 N A) (x : I → Fin N → L)
    (D : T ⊕ I × Fin n → Derivation k L L) (M : ℕ) (g : L) (O : ValuationSubring L) : Prop :=
  ∀ (l : I → Fin N) (S : I → Fin n → Fin N) (ι : I → Fin (N - (n + 1)) → J) (κ : I → Fin (N - (n + 1)) → Fin N),
    (∀ i, (∀ j, j ∈ Set.range (κ i) ↔ j ≠ l i ∧ j ∉ Set.range (S i)) ∧ x i (l i) ≠ 0 ∧ (∀ j, x i j / x i (l i) ∈ O) ∧
      O.valuation (eval₂ φ ((x i (l i))⁻¹ • x i) (v015178 G (ι i) (κ i))) = 1) → O.valuation g ≤ O.valuation
        (Matrix.of fun u v : I × Fin n => D (.inr u) (x v.1 (S v.1 v.2) / x v.1 (l v.1))).det ^ M

structure w232148 (κ : ℕ) (τ : Fin p → E) (y : Fin m → E) (η : Fin r × Fin n → L)
    (D : Fin p ⊕ Fin r × Fin n → Derivation k L L) (ω : L) : Prop where
  fg : (⊤ : IntermediateField E L).FG
  basis : IsTranscendenceBasis E η
  dual : ∀ u v, D u (Sum.elim (fun i => algebraMap E L (τ i)) η v) = if u = v then 1 else 0
  ne : ω ≠ 0
  reg : ∀ i, v703907 D (ω * algebraMap E L (v122109 y i) ^ κ)

structure v607959 (d : ℕ) (G : J → v288669 N E) (x : Fin r → Fin N → L) (D : Fin p ⊕ Fin r × Fin n → Derivation k L L)
    (ω : L) : Prop where
  w002935 : w128340 n d 0 0 G
  on : ∀ i, w662836 (gen G) (algebraMap E L) (x i)
  w683382 : ∀ u i j, u.1 ≠ i → D (.inr u) (x i j) = 0
  int : ∀ O, Over E O → w322511 (algebraMap E L) G x D 1 ω O

structure w786285 {σ : v088177} (G' : J' → v288669 σ.N' E) (P : w689945 σ E) (x : Fin σ.r → Fin σ.N → L)
    (D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L) (ω : L) (z : Fin σ.N' → L) : Prop where
  w002935 : w128340 (σ.r * σ.n) σ.d' 0 0 G'
  w630204 : w597018 G' z
  top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤
  pos : 0 < σ.e
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  cover : ∀ (K : Type) [Field K] (φ : E →+* K) w, w662836 (gen G') φ w → ∃ β, eval₂ φ w (P.h β) ≠ 0
  val : ∀ β, P.h β ≠ 0 → aeval z (P.h β) ≠ 0 ∧ (∀ i, P.v749107 (algebraMap E L) β z i = (x i (σ.l β i))⁻¹ • x i) ∧
    aeval z (P.u β) / aeval z (P.h β) * (Matrix.of fun u v : Fin σ.r × Fin σ.n =>
      D (.inr u) (P.v749107 (algebraMap E L) β z v.1 (σ.S β v.1 v.2))).det = ω

end Defs

def w617922 : Prop := ∀ (N n d q M : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L] [Algebra k L]
  [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → v288669 N A) (t : T → L)
  (η : I × Fin n → L) (y : Fin q → L) (x : I → Fin N → L) (D : T ⊕ I × Fin n → Derivation k L L) (g : L),
  (∀ j, (G j).IsHomogeneous d) → (∀ i, w662836 (gen G) φ (x i)) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ {w | ∃ i j j', w = x i j / x i j'}) = ⊤ → w803620.w387038 (Sum.elim t η) D →
  w803620.w161820 D M (fun _ => 1) g → ∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → w322511 φ G x D M g O

def w944772 (Q : ∀ (N _n _d p : ℕ) (E J H : Type) [Field E] [Algebra w340002 E] [Fintype J] (_ : Fin p → E)
    (_ : Fin p → Derivation w340002 E E) (_ : Option H → J → v288669 N E), Prop) : Prop :=
  ∀ (N n d p : ℕ) (E R J H : Type) [Field E] [Algebra w340002 E] [Field R] [Algebra E R] [Fintype J] [Fintype H]
    (τ : Fin p → E) (δ : Fin p → Derivation w340002 E E) (G : Option H → J → v288669 N E) (x : Option H → Fin N → R), v696127 τ δ →
    Algebra.trdeg E R = n → w803620.v775441 E R → GT.w909576 E R → w788527 E R →
    (∀ h, w128340 n d 0 0 (G h) ∧ w037192 (G h) (x h)) → Q N n d p E J H τ δ G

def w094564 : Prop := w944772 fun N n d p E _ H _ _ _ τ δ G => ∀ (m κ : ℕ) (y : Fin m → E) (A : Subalgebra w340002 E),
  w774392 τ δ y A → (∀ j α, (G none j).coeff α ∈ A) → ∃ (r : ℕ) (L : Type) (_ : Field L) (_ : Algebra w340002 L)
    (_ : Algebra E L) (_ : IsScalarTower w340002 E L) (η : Fin r × Fin n → L) (D : Fin p ⊕ Fin r × Fin n → Derivation w340002 L L)
    (ω : L) (x : Option H → Fin r → Fin N → L), w232148 κ τ y η D ω ∧ (∀ h, v607959 d (G h) (x h) D ω) ∧
      ∀ O : ValuationSubring L, Over w340002 O → (∀ i, algebraMap E L (y i) ∈ O) → w322511 (algebraMap E L) (G none) (x none) D 1 ω O

def w462150 (Q : ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    (n r m p _κ : ℕ) (_ : Fin p → E) (_ : Fin m → E) (_ : Subalgebra k E)
    (_ : Fin p ⊕ Fin r × Fin n → Derivation k L L) (_ : L), Prop) : Prop :=
  ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [Fintype J] (n r m p κ : ℕ) (τ : Fin p → E) (δ : Fin p → Derivation k E E) (y : Fin m → E)
    (A : Subalgebra k E) η D ω, v696127 τ δ → w774392 τ δ y A → w232148 κ τ y η D ω → Q k E L J n r m p κ τ y A D ω

def w900295 : Prop := w462150 fun _ E L J _ _ _ _ _ _ _ n r _ _ _ _ _ _ D ω => ∀ (N d : ℕ) (H : Type) [Fintype H]
  (G : H → J → v288669 N E) (x : H → Fin r → Fin N → L), (∀ h, v607959 d (G h) (x h) D ω) →
  ∃ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → v288669 N' E) (P : H → w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
    (z : Fin N' → L), ∀ h, w786285 G' (P h) (x h) D ω z

def w103904 (Q : ∀ (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (σ : v088177) (m p _κ : ℕ)
    (_ : Fin p → A) (_ : Fin m → A) (_ : J → v288669 σ.N A) (_ : J' → v288669 σ.N' A) (_ _ : w689945 σ A) (_ : Prop), Prop) : Prop :=
  w462150 fun k E L J _ _ _ _ _ _ _ n r m p κ τ y A₀ D ω => ∀ (N d N' d' q e q' : ℕ) (l : _) (S : _) (G : J → v288669 N E)
    (x x₂ : Fin r → Fin N → L) (G' : Fin q' → v288669 N' E) (P P₂ : w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ E) (z : Fin N' → L),
    v607959 d G x D ω → w786285 G' P x D ω z → w786285 G' P₂ x₂ D ω z → ∃ T : Set E, T.Finite ∧
      ∀ (A : Subalgebra k E) (τ₁ : Fin p → A) (y₁ : Fin m → A) (G₁ : J → v288669 N A) (w315772 : Fin q' → v288669 N' A)
        (P₁ P₃ : w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ A), A.FG → T ⊆ A → (∀ i, (τ₁ i : E) = τ i) →
        (∀ i, (y₁ i : E) = y i) → w910061 (A.val : A →+* E) G₁ = G → w910061 (A.val : A →+* E) w315772 = G' →
        P₁.w910061 (A.val : A →+* E) = P → P₃.w910061 (A.val : A →+* E) = P₂ → Q k A J (Fin q') _ m p κ τ₁ y₁ G₁ w315772 P₁ P₃
          ((∃ G₀ : J → v288669 N A₀, w910061 (A₀.val : A₀ →+* E) G₀ = G ∧ w128340 n d 0 0 G₀) ∧ ∀ O : ValuationSubring L, Over k O →
            (∀ i, algebraMap E L (y i) ∈ O) → w322511 (algebraMap E L) G x D 1 ω O)

def w727812 : Prop := w103904 fun _ _ _ _ _ _ _ _ σ _ _ _ _ _ G G' P P₂ _ =>
  w128340 (σ.r * σ.n) σ.d' 0 0 G' ∧ w039318 G G' P ∧ w379608 G' P P₂

def w728145 : Prop := w103904 fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' P _ _ => w376285 k G' P

def w766228 : Prop := w103904 fun k _ _ _ _ _ _ _ _ _ _ κ τ y _ G' P _ _ => w214270 k κ τ y G' P

def v441415 : Prop := ∀ (k L ι κ : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Finite ι] [Finite κ] (y : ι → L)
  (f : L) (g : κ → L), (∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)) →
  ∃ (B : ℝ) (c : ℕ), ∀ (C : Subalgebra k L) (φ : C →ₐ[k] ℂ) (y' : ι → C) (f' : C) (g' : κ → C) (R : ℝ),
    (∀ i, (y' i : L) = y i) → (f' : L) = f → (∀ j, (g' j : L) = g j) → 1 ≤ R → (∀ i, ‖φ (y' i)‖ ≤ R) →
      ∃ j, ‖φ f'‖ ≤ B * R ^ c * ‖φ (g' j)‖

def w183804 : Prop := w103904 fun k _ _ _ _ _ _ _ _ _ _ _ _ y G G' P _ h => h → w834019 k y G G' P

end w675311.B
