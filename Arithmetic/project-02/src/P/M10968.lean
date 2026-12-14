import P.M80287
import P.M82969
import P.M13235

noncomputable section
namespace w439130.v240138
open w563048.V IsLocalRing Polynomial IntermediateField Module TensorProduct CategoryTheory AlgebraicGeometry w285463
open scoped Classical Polynomial.Bivariate

structure w667230 (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  b : X ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper b]
  ι : X.functionField →+* F

attribute [instance] w667230.integral w667230.proper

namespace w667230
variable {F : Type} [Field F] (M : w667230 F)

def v129527 (y : M.X) : Subring F := (w461946 y).map M.ι

def w449565 (U : M.X.Opens) (A : Subring F) : Prop := IsAffineOpen U ∧ genericPoint M.X ∈ U ∧
  M.ι '' v124024 U = A ∧ ∀ y, y ∈ U ↔ A ≤ M.v129527 y

end w667230

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

structure v506607 {Q : Fin m → v921748 K L} {d : Derivation K L L} {k : ℕ} (A : v420879 Q d k) : Type 1 where
  X : w667230 L
  T : w667230 K
  π : X.X ⟶ T.X
  [proper : IsProper π]
  V : Fin A.n → T.X.Opens
  U : Fin A.n → Bool → X.X.Opens
  w667821 : ∀ j ∈ A.J, T.w449565 (V j) (v449027 A.ρ j) ∧ (∀ b, X.w449565 (U j b) ((A.Δ j).ring (v449027 A.ρ j) b)) ∧
    π ⁻¹ᵁ V j = U j false ⊔ U j true
  cover : ∀ t, ∃ j ∈ A.J, t ∈ V j
  compat : ∀ (y : X.X) (a : T.X.presheaf.stalk (π y)),
    X.ι (algebraMap _ _ (π.stalkMap y a)) = algebraMap K L (T.ι (algebraMap _ _ a))
  w189907 : ∀ y, ∃ j ∈ A.J, ∃ b, ∃ c ∈ (A.Δ j).w961102 b, ∃ O, y ∈ O ∧ O ≤ U j b ∧ X.w449565 O (c.ring (v449027 A.ρ j))

def v506607.v005351 {Q : Fin m → v921748 K L} {d : Derivation K L L} {k : ℕ} {A : v420879 Q d k} (S : v506607 A) (l : L)
    (g : S.X.X → S.X.X.functionField) (w : w289150 K L m → L) : Prop := ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).w961102 b, ∀ y,
  c.ring (v449027 A.ρ j) ≤ S.X.v129527 y → w883243 (S.X.v129527 y) (l * S.X.ι (g y) / w c)

structure w233111 (Δ : w194980 K L m) (R : Subring K) (Q : Fin m → v921748 K L) (E : Type) {M : Type} [Field E] [Field M]
    [Algebra E M] (P : Set (ValuationSubring M)) : Type where
  ψ : R →+* E
  χ : ∀ b, Δ.ring R b →+* M
  x : M
  tr : Transcendental E x
  const : ∀ b a, χ b (algebraMap R _ a) = algebraMap E M (ψ a)
  overlap : ∀ (y : Δ.ring R false) (y' : Δ.ring R true) (n : ℕ), y.1 = y'.1 * Δ.f ^ n → χ false y = χ true y' * x ^ n
  range : ∀ b, gen (⊤ : Subring E) (Set.range (χ b)) = w163803 (⊤ : Subring E) (if b then x⁻¹ else x)
  inj : ∀ b, letI := ψ.toAlgebra; ∀ Λ : E ⊗[R] Δ.ring R b →+* M, (∀ a y, Λ (a ⊗ₜ y) = algebraMap E M a * χ b y) →
    Function.Injective Λ
  marks : ∀ b, ∀ c ∈ Δ.w961102 b, ∀ (h a : Δ.ring R b) (O : ValuationSubring M), h.1 = c.val c.h → a.1 = c.v294300 Q →
    Over E O → (if b then x⁻¹ else x) ∈ O → O.valuation (χ b h) = 1 → (O.valuation (χ b a) < 1 ↔ O ∈ P)

structure v214822 (m : ℕ) : Type 1 where
  K : Type
  L : Type
  [small : Field K]
  [closed : IsAlgClosed K]
  [zero : CharZero K]
  [w865349 : Field L]
  [algebra : Algebra K L]
  [fn : w523590 K L]
  Q : Fin m → v921748 K L
  d : Derivation K L L
  ne : d ≠ 0
  A : v420879 Q d 16
  j : Fin A.n
  mem : j ∈ A.J

attribute [instance] v506607.proper v214822.small v214822.closed v214822.zero v214822.w865349 v214822.algebra v214822.fn

def v214822.v753664 (σ : v214822 m) (E : Type) {M : Type} [Field E] [Field M] [Algebra E M] (P : Set (ValuationSubring M)) :
    Prop := Nonempty (w233111 (σ.A.Δ σ.j) (v449027 σ.A.ρ σ.j) σ.Q E P)

structure w887255 (N : ℕ) (P : Fin m → v921748 K L) (x y : L) (G : K[X][Y]) (a b : Fin m → K) : Prop where
  tr : Transcendental K x
  monic : G.Monic
  degree : G.natDegree = finrank K⟮x⟯ L
  le : G.natDegree ≤ N ∧ ∀ i, (G.coeff i).natDegree ≤ N
  root : aevalAeval x y G = 0
  top : K⟮x, y⟯ = ⊤
  point : ∀ j (P' : v921748 K L), P' = P j ↔ P'.1 (x - algebraMap K L (a j)) < 1 ∧ P'.1 (y - algebraMap K L (b j)) < 1

def w758531 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → v921748 K L} {d : Derivation K L L}
    {k : ℕ} {A : v420879 Q d k}, v506607 A → Prop) : Prop := w373576 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → v921748 K L)
  (d : Derivation K L L) (k : ℕ) (A : v420879 Q d k) (S : v506607 A), d ≠ 0 → 0 < k → P S

def v587466 : Prop := ∀ (F : Type) [Field F] [CharZero F], (∀ (ι : Type) [Fintype ι] (ρ : ι → F), ρ ≠ 0 →
  ∃ (M : w667230 F) (U : ι → M.X.Opens), (∀ j, ρ j ≠ 0 → M.w449565 (U j) (v449027 ρ j)) ∧ ∀ y, ∃ W : ValuationSubring F,
    M.v129527 y ≤ W.toSubring ∧ ∀ j, ρ j ≠ 0 → v449027 ρ j ≤ W.toSubring → y ∈ U j) ∧ ∀ M : w667230 F,
  (∀ U A, M.w449565 U A → ∀ h ∈ A, h ≠ 0 → ∃ O ≤ U, M.w449565 O (Subring.closure (insert h⁻¹ A))) ∧
    ∀ (F' : Type) [Field F'] (i : F →+* F') (M' : w667230 F'), (∀ y, ∃ U A, M.w449565 U A ∧ A.map i ≤ M'.v129527 y) →
      ∃ π : M'.X ⟶ M.X, IsProper π ∧ ∀ (y : M'.X) (a : M.X.presheaf.stalk (π y)),
        M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))

def w580007 : Prop := w373576 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → v921748 K L) (d : Derivation K L L) (k : ℕ)
  (A : v420879 Q d k), Nonempty (v506607 A)

def w505037 : Prop := w758531 fun S => GeometricallyConnected S.π

def w457230 : Prop := w373576 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → v921748 K L) (R : Subring K) (c : w289150 K L m),
  c.w767388 R Q → (∃ δ : Derivation R (c.ring R) (c.ring R), w251316 δ ∧ w300133 δ ∧ ∀ y : c.ring R, y.1 = c.φ →
    w883243 (c.ring R) ((δ y).1 / c.val (derivative c.G))) ∧ ∃ a : c.ring R, a.1 = c.v294300 Q ∧ a ≠ 0 ∧
      Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
        ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1

def w521400 : Prop := w758531 fun {_ L} _ _ _ {_ _ d _ _} S => ∃ (θ : Ω[S.X.X.functionField⁄Base S.π])
  (c : S.X.X → S.X.X.functionField) (l : L), θ ≠ 0 ∧
  (∀ y, ∃ U e, y ∈ U ∧ w290935 S.π U (e • θ) ∧ ∀ z ∈ U, w784698 z (e / c z)) ∧
    S.v005351 l c fun c => d c.φ / c.val (derivative c.G)

def w197833 : Prop := w758531 fun {_ _} _ _ _ {_ Q _ _ _} S => ∃ (Z : Scheme.{0}) (z : Z ⟶ S.X.X)
  (f : S.X.X → S.X.X.functionField), IsClosedImmersion z ∧ Etale (z ≫ S.π) ∧ (∀ y, ∃ (U : S.X.X.affineOpens)
    (h : genericPoint S.X.X ∈ U.1) (a : Γ(S.X.X, U.1)), y ∈ U.1 ∧ z.ker.ideal U = Ideal.span {a} ∧
      ∀ w ∈ U.1, w784698 w ((S.X.X.presheaf.germ U.1 _ h a : S.X.X.functionField) / f w)) ∧
    S.v005351 1 f (fun c => c.v294300 Q) ∧ ∀ y, y ∈ Set.range z ↔ ¬ w784698 y (f y)

def w341165 : Prop := w758531 fun {_ L} _ _ _ {_ Q d k _} S => ∀ (l : L) g, S.v005351 l g (fun c => c.v222264 Q d) →
  w440953 S.π g ∧ ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), v381033 g s r k

def w889172 : Prop := w758531 fun {_ _} _ _ _ {_ Q _ _ A} S => ∀ j ∈ A.J, ∀ (E : Type) [Field E] [CharZero E]
  (C : w285463 E) (P : Set (ValuationSubring C.field)) f, w233111 (A.Δ j) (v449027 A.ρ j) Q E P →
  S.v005351 1 f (fun c => c.v294300 Q) → ∃ (t : Spec (.of E) ⟶ S.T.X) (i : C.X ⟶ S.X.X), IsPullback i C.hom S.π t ∧
    ∀ p : C.X, ¬ w784698 (i p) (f (i p)) ↔ ∃ O ∈ P, O.toSubring = w461946 p

def w561867 : Prop := ∀ g m : ℕ, ∃ N, w373576 fun K L _ _ _ => ∀ P : Fin m → v921748 K L, w236986 K L = g → Function.Injective P →
  ∃ x y G a b, w887255 N P x y G a b

def w535222 : Prop := w253974 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → v921748 K L) d k (Δ : w194980 K L m) (R : Subring K),
  d ≠ 0 → Δ.w767388 R Q d k → (∀ b, ∀ c ∈ Δ.w961102 b, c.w755449 ⊤) ∧ (R ≤ W.toSubring →
    (∀ b, ∀ c ∈ Δ.w961102 b, c.w755449 R) → ∀ V, w037300 W Δ.f = {V} → Nonempty (w233111 Δ R Q (ResidueField W)
      {O | ∃ j P, O = P.1.valuationSubring ∧ v782116.v807956 ⟨V, P⟩ Δ.f = v807956 W Δ.f (w404988 W (Q j))}))

def v900284 : Prop := w253974 fun {K} L _ _ _ W => ∀ (k M : Type) [Field k] [IsAlgClosed k] [Field M] [Algebra k M] [w523590 k M]
  (ψ : W →+* k) (x y : L) (G : W[X][Y]) (x' y' : M), Function.Surjective ψ → Transcendental K x → G.Monic →
  K⟮x, y⟯ = ⊤ → aevalAeval x y (G.map (mapRingHom W.subtype)) = 0 → Transcendental k x' → k⟮x', y'⟯ = ⊤ →
  G.natDegree = finrank k⟮x'⟯ M → aevalAeval x' y' (G.map (mapRingHom ψ)) = 0 → w236986 k M ≤ w236986 K L ∧
    ∃ (V : v005280 L W) (e : ResidueField W ≃+* k) (e' : V.v760515 ≃+* M), w037300 W x = {V} ∧ y ∈ V.V ∧ e' (V.v040221 x) = x' ∧
      e' (V.v040221 y) = y' ∧ (∀ a, e (residue W a) = ψ a) ∧ (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧
      G.natDegree = finrank K⟮x⟯ L

def w597018 : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (σ : Fin N → v214822 m), ∀ (M : Type) [Field M]
  [Algebra (AlgebraicClosure ℚ) M] [w523590 (AlgebraicClosure ℚ) M] (P : Fin m → v921748 (AlgebraicClosure ℚ) M),
  w236986 (AlgebraicClosure ℚ) M = g → Function.Injective P →
    ∃ i, (σ i).v753664 (AlgebraicClosure ℚ) (Set.range fun j => (P j).1.valuationSubring)

def w353198 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (m : ℕ), P.v838020 = m → ∃ (M : Type)
  (_ : Field M) (_ : Algebra (AlgebraicClosure ℚ) M) (_ : w523590 (AlgebraicClosure ℚ) M)
  (y : Fin m → v921748 (AlgebraicClosure ℚ) M), w236986 (AlgebraicClosure ℚ) M = P.C.w236986 ∧ Function.Injective y ∧
  ∀ σ : v214822 m, σ.v753664 (AlgebraicClosure ℚ) (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra F E) (τ : P.v265048 E m),
      σ.v753664 E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = w461946 (τ.y j).v903378}

end w439130.v240138
