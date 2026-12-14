import P.M32467
import P.M27466

noncomputable section

open MvPolynomial IsLocalRing w341306 IntermediateField w675311.B w675311.w403748

namespace w675311.D

def w156835 {N : ℕ} {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal (v288669 N A)) : Ideal (v288669 N A) :=
  (v609327 (J.map (map (residue A)))).comap (map (residue A))

def w431424 (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (v288669 N K))
    (_ : Ideal (v288669 N O)), Prop) : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K)
  (I : Ideal (v288669 N K)), w887255 n d a b I → w755449 n (I.comap (map O.subtype)) → Q N n d a b K O I (I.comap (map O.subtype))

def w992467 : Prop := ∀ (N m : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (I : Ideal (v288669 N K)),
  (∃ G : Fin (w276638 N m).card → v288669 N O, ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous m) ∧
    ∀ f : v288669 N K, f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : v288669 N O), f₀.IsHomogeneous m ∧ f - C c * map O.subtype f₀ ∈ I ∧
      ∀ g : v288669 N O, map O.subtype g ∈ I → g.IsHomogeneous m → map (residue O) g ≠ map (residue O) f₀

def v698914 : Prop := w431424 fun N _ _ _ _ K _ O I J => I.IsPrime ∧ (w156835 J).IsPrime ∧ (∀ l, X l ∉ w156835 J) ∧ ∃ e,
  ∀ (f : v288669 N K) (m : ℕ), e ≤ m → f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : v288669 N O), f₀.IsHomogeneous m ∧
    f₀ ∉ w156835 J ∧ f - C c * map O.subtype f₀ ∈ I

def v774258 : Prop := ∀ (N : ℕ) (A k : Type) [CommRing A] [IsLocalRing A] [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 →
  ∃ (k' : Type) (_ : Field k') (φ' : ResidueField A →+* k') (x' : Fin N → k'), x' ≠ 0 ∧ ∀ (f : v288669 N A) (m : ℕ),
    f.IsHomogeneous m → eval₂ φ x f = 0 → eval₂ (φ'.comp (residue A)) x' f = 0

def w533473 : Prop := W.w820705 fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → v288669 N O),
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) → v589840 (N - (n + 1)) G ∧
    ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) x, w662836 (gen G) (φ.comp (residue O)) x → w662836 J (φ.comp (residue O)) x

def w930752 : Prop := ∀ (N n : ℕ) (k J : Type) [Field k] [Fintype J] (I : Ideal (v288669 N k)) (G : J → v288669 N k), w755449 n I →
  (∀ j, G j ∈ I) → v589840 (N - (n + 1)) G → (∀ (k' : Type) [Field k'] (φ : k →+* k') x, w662836 (gen G) φ x → w662836 I φ x) →
    w802996 (N - (n + 1)) G ∧ v609327 (gen G) = v609327 I

def w255632 : Prop := w431424 fun N _ _ _ _ _ _ O _ J => ∀ (q D : ℕ) (G : Fin q → v288669 N O),
  (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) → v609327 (gen (w910061 (residue O) G)) = v609327 (J.map (map (residue O))) → v609327 (gen G) = J

def w187943 : Prop := w431424 fun N n d a b _ _ O _ J => ∀ (q : ℕ) (G : Fin q → v288669 N O),
  (∀ j, (G j).IsHomogeneous d) → v589840 (N - (n + 1)) G → v609327 (gen G) = J → ∃ e γ, w487496 n a b e J γ

def w264219 : Prop := ∀ N d : ℕ, ∃ D, ∀ (n a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (v288669 N K)),
  w887255 n d a b I → w887255 n D a b I ∧ ∀ O : ValuationSubring K, w856574 n O I → w060234 n D a b O I

def w713815 : Prop := ∀ s N c d : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (w141595 s N d) ℚ)
  (a : w141595 s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ w141595 s N d) ℚ), w193246 a ψ (w972646 N 1) ∧
    ∀ (K : Type) [Field K] [CharZero K] (y : w141595 s N d → K), (∀ O, w767388 ψ O y ↔ w966096 c d O (w770926 y)) ∧ ∀ γ,
      w770926 (w754151 a γ y) = C (γ (.inr (0, 0))) * w547636 (Matrix.of fun i j => γ (.inl (i, j))) (w770926 y)

def w743779 : Prop := ∀ (s N d p : ℕ) (E : Type) [Field E] [CharZero E] (x : w141595 s N d → E) (τ : Fin p → E)
  (g : GL (Fin N) (AlgebraicClosure E)) (u₀ : MvPolynomial (w141595 s N d) ℚ) (w : Fin p → MvPolynomial (w141595 s N d) ℚ),
  adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, w135607 (algebraMap E (AlgebraicClosure E) ∘ τ) ((w547636 g.val (map (algebraMap E _) (w770926 x))).coeff α)) →
    ∃ u : MvPolynomial (w141595 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
      ∃ c : Finset (w572068 s N Ω), ∀ y, w565168 x y → aeval y (u * u₀) ≠ 0 → (∀ a, v a = aeval y (w a) / aeval y u₀) →
        ∃ h : GL (Fin N) Ω, w547636 h.val (w770926 y) ∈ c

def w011840 (a b : ℕ) : Prop := ∀ (s N n d t : ℕ) (E : Type) [Field E] [CharZero E] (x : w141595 s N d → E)
  (ψ : Fin t → MvPolynomial (w141595 s N d) ℚ), adjoin ℚ (Set.range x) = ⊤ → w371974 n d a b (w770926 x) →
  (∀ O, w767388 ψ O x → w966096 (N - (n + 1)) d O (w770926 x)) → ∃ (p : ℕ) (τ : Fin p → E) (g : GL (Fin N) (AlgebraicClosure E)),
    w753812 x ψ τ ∧
      ∀ α, w135607 (algebraMap E (AlgebraicClosure E) ∘ τ) ((w547636 g.val (map (algebraMap E _) (w770926 x))).coeff α)

def w932775 {s N : ℕ} {K : Type} [Field K] (n d a b : ℕ) (T : Finset K) (F : w572068 s N K) : Prop := w371974 n d a b F ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ (u : Kˣ) (g : GL (Fin N) K), w279385 n d a b O (C (u : K) * w547636 g.val F)

def w233268 : Prop := ∀ a b, 0 < a → w011840 a b → ∀ (s N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ c : Finset (w572068 s N (AlgebraicClosure K)), ∀ F : w572068 s N K, w932775 n d a b T F →
    ∃ h : GL (Fin N) (AlgebraicClosure K), w547636 h.val (map (algebraMap K _) F) ∈ c

def w661593 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : w572068 s N L), w371974 n d a b F →
  {g : GL (Fin N) L | w547636 g.val F = F}.Finite

def w065285 : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (A : Matrix (Fin N) (Fin N) L) (c : L),
  O.valuation (e : L) = 1 → O.valuation c = 1 → A ^ e = c • (1 : Matrix _ _ L) →
  (∀ i j, O.valuation ((A - 1) i j) < 1) → ∃ ζ : L, A = ζ • (1 : Matrix _ _ L)

def w627304 : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F F' : w572068 s N K) (g : GL (Fin N) Ω) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (e : ℕ), 0 < a →
  w932775 n d a b T F → w932775 n d a b T F' → map (algebraMap K Ω) F' = w547636 g.val (map (algebraMap K Ω) F) →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → w827422 O σ → O.valuation (e : Ω) = 1 → (g.val.map σ * (g⁻¹).val) ^ e = 1 →
    ∃ ζ : Ω, g.val.map σ = ζ • g.val

def w595090 : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F₀ : w572068 s N K), 0 < a → v452669 K → w932775 n d a b T F₀ → ∃ c : Finset (w572068 s N K), ∀ F,
    w932775 n d a b T F → (∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = w547636 g.val (map (algebraMap K Ω) F₀)) →
      ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * w547636 γ.val F ∈ c

def w173945 (N d q : ℕ) (j : Fin q) : v288669 N (MvPolynomial (Fin q × w276638 N d) ℚ) := w596710 fun α => X (j, α)

def w975626 : Prop := ∀ N c d q : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × w276638 N d) ℚ)
  (a : Fin q × w276638 N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × w276638 N d) ℚ),
  w193246 a ψ (w972646 N q) ∧ (∀ j, (w173945 N d q j).IsHomogeneous d) ∧ ∀ (K : Type) [Field K] [CharZero K],
    (∀ G : Fin q → v288669 N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, v892529 (w173945 N d q) y = G) ∧ ∀ y : _ → K,
      (∀ O, w767388 ψ O y ↔ w206144 c O (v892529 (w173945 N d q) y)) ∧ ∀ γ j, v892529 (w173945 N d q) (w754151 a γ y) j =
        ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (v892529 (w173945 N d q) y j')

def w699860 {N : ℕ} {K J : Type} [Field K] (D : ℕ) (I : Ideal (v288669 N K)) (G : J → v288669 N K) : Prop :=
  ∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous D

def w556502 : Prop := ∀ N n d : ℕ, ∃ D q : ℕ, ∀ (K : Type) [Field K] [CharZero K] (T : Finset K) (I : Ideal (v288669 N K)),
  w967190.v407544 n d T I → (∀ (g : GL (Fin N) K) (G : Fin q → v288669 N K), w699860 D (move g I) G →
    v609327 (gen G) = move g I ∧ w369230 n D G) ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      ∃ (g : GL (Fin N) K) (G : Fin q → v288669 N K), w699860 D (move g I) G ∧ w206144 (N - (n + 1)) O G

def w585701 {N n : ℕ} {K : Type} [Field K] (I : Ideal (v288669 N K)) (χ : v288669 (n + 1) K) : Prop := χ ≠ 0 ∧ ∃ (R : Type)
  (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    w785506.w199692 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ Algebra.trdeg (AlgebraicClosure K) R = n ∧
      adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧ aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0

def w627523 : Prop := w390432 fun N n d E _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → E) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure E) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → w029298 (w910061 (algebraMap E (AlgebraicClosure E)) (v892529 G y)) x →
  Algebra.trdeg (AlgebraicClosure E) R' = n → w995979 n R' (algebraMap E (AlgebraicClosure E) ∘ τ) →
  ∃ (u : MvPolynomial ι ℚ) (χ : v288669 (n + 1) (MvPolynomial (Fin p) ℚ)), aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K]
    (y' : ι → K), w565168 y y' → aeval y' (u * u₀) ≠ 0 → w369230 n d (v892529 G y') → w585701 (v609327 (gen (v892529 G y')))
      (map (aeval fun a => aeval y' (w a) / aeval y' u₀ : _ →ₐ[ℚ] K).toRingHom χ)

def w287854 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ c : Finset (v288669 (n + 1) K), ∀ I : Ideal (v288669 N K), w967190.v407544 n d T I → ∃ χ ∈ c, w585701 I χ

def w657308 : Prop := ∀ (N n : ℕ) (K : Type) [Field K] (χ : v288669 (n + 1) K) (𝓘 : Set (Ideal (v288669 N K))),
  (∀ I ∈ 𝓘, w585701 I χ) → ∃ s : Finset (Ideal (v288669 N K)), ∀ I ∈ 𝓘, ∃ J ∈ s, J ∈ 𝓘 ∧ w785506.v405209 (AlgebraicClosure K) I J

def w673471 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (J : Ideal (v288669 N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := V.comap (algebraMap K R) = O ∧
  (∀ (f : v288669 N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ w156835 J)) ∧
  ∀ w : R, ∃ (c : K) (f g : v288669 N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ w156835 J ∧ g ∉ w156835 J ∧
    w = algebraMap K R c * (aeval x (map O.subtype f) / aeval x (map O.subtype g))

def w341739 : Prop := w431424 fun N _ _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R),
  w785506.w199692 I x → ∃ V, w673471 J x V

def w800723 : Prop := w431424 fun N n _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R) V
  (y : Fin n → R) (D : Fin n → Derivation K R R), w785506.w199692 I x → w673471 J x V → w803620.w387038 y D → w807706 O V D

def w582018 : Prop := ∀ (n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring K)
  (V : Bool → ValuationSubring R) (y : Fin n → R) (D : Fin n → Derivation K R R), w803620.w387038 y D → GT.w909576 K R →
  (∀ i, (V i).comap (algebraMap K R) = O ∧ w807706 O (V i) D ∧
    ∀ w, ∃ c, (V i).valuation w = (V i).valuation (algebraMap K R c)) → V true = V false

def w352137 : Prop := ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (V : ValuationSubring R) (γ : R ≃ₐ[K] R) (e : ℕ),
  (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap K R c)) → w827422 V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def w147531 : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (T : Finset K) (I I' : Ideal (v288669 N K)) (x x' : Fin N → R)
  (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), w967190.v407544 n d T I → w967190.v407544 n d T I' →
  w785506.w199692 (I.map (map (algebraMap K Ω))) x → w785506.w199692 (I'.map (map (algebraMap K Ω))) x' →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → O.valuation (Nat.card (R ≃ₐ[Ω] R) : Ω) = 1 → w827422 O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

end w675311.D
