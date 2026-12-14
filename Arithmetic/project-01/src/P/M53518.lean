import P.M56369
import P.M11862

noncomputable section

open MvPolynomial w439130.V.w052580 Filter CategoryTheory AlgebraicGeometry

namespace w439130.w772194.v795747

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def w193029 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def w311490 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : w187923 k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (w193029 g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => w172914 k p (z a e) : w187923 k K p m)

def w015583 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := w502629 k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → w187923 k K n m), w816067 k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → w311490 g d x O (ω i)

def w091438 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y : v827334 k K)
  (n s d e : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (G : MvPolynomial (Fin (Y.M + 1)) k), 0 < n →
  w502629 k K n → (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → G.IsHomogeneous e → aeval Y.x G ≠ 0 →
  w910908 {y : v506607 (Y.M + 1) | w733592.w405265 Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0} →
    w015583 g d Y.x n

def w360671 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : v827334 k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → w015583 g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | w733592.w405265 Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → w193029 g d y.rep O}.Finite

def w524912 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N s d : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)) (g : Fin s → MvPolynomial (Fin N) k), (⊤ : IntermediateField ℚ k).FG →
  (∀ f ∈ G ∪ H, ∃ e, f.IsHomogeneous e) → (∀ l, (g l).IsHomogeneous d) →
  w910908 {y : v506607 N | y ≠ 0 ∧ (∀ f ∈ G, aeval y f = 0) ∧ ∃ l, aeval y (g l) ≠ 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F] (T : Finset F),
    {x : Projectivization F (Fin N → F) | (∀ f ∈ G, aeval x.rep f = 0) ∧ (∃ h ∈ H, aeval x.rep h ≠ 0) ∧
      ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → w193029 g d x.rep O}.Finite

def v378907 : Prop := ∃ R : w947660.w748736.{0}, w947660.w530566 R

def v137734 : Prop := ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
  [Smooth f] [QuasiCompact f] [IsIntegral X] (J : X.IdealSheafData), J ≠ ⊥ → ∃ t : w947660.w129261 X,
    Nonempty t.top ∧ Smooth (t.v387898 ≫ f) ∧ w947660.w700544 (J.comap t.v387898) ∧
      w947660.w628910 (w947660.w186931 t.v387898 J.support)

def w720823 (Y : v827334 k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) :
    Prop := ∃ ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X,
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.w667821 b))) ∧
    Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η) ∧ (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.w667821 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b) ∉ q.asIdeal

def w537895 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : v827334 k K) (X : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) (t : w947660.w129261 X), w720823 Y f η →
    Nonempty t.top → ∃ (Y' : v827334 k K) (η' : Spec (CommRingCat.of K) ⟶ t.top), w720823 Y' (t.v387898 ≫ f) η' ∧
      η' ≫ t.v387898 = η ∧ ∀ b', ∃ b, Y.w667821 b ≤ Y'.w667821 b'

def w096905 (Y₀ Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ) : Prop := ∀ b,
  Algebra.Smooth k (Y.w667821 b) ∧ ∃ b₀, Y₀.w667821 b₀ ≤ Y.w667821 b ∧ ∀ q : PrimeSpectrum (Y.w667821 b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.w461946 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.w461946 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.w461946 b q → w / z i ∈ Y.w461946 b q) ∧
      (∀ w ∈ Y.w461946 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.w461946 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.w461946 b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.w461946 b q

def w941595 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ : v827334 k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), w502629 k K n → (∀ l, (g l).IsHomogeneous d) →
    (∃ l, aeval Y₀.x (g l) ≠ 0) → ∃ Y, w096905 Y₀ Y g d n

def w164355 : Prop := ∀ (k K W : Type) [Field k] [Field K] [Algebra k K] [AddCommGroup W] [Module K W]
  (Y : v827334 k K) (M : ∀ b, Submodule (Y.w667821 b) W), (∀ b, (M b).FG) →
  (∀ b c, ∀ w ∈ M b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ M c) → ∃ (R e : ℕ) (ν : Fin R → W),
    ∀ b, M b = Submodule.span (Y.w667821 b) (Set.range fun i => (Y.x b ^ e)⁻¹ • ν i)

def w343400 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : v827334 k K) (s d e : ℕ)
  (g : Fin s → K) (w : K), (∀ b, w / Y.x b ^ (d + e) ∈ Submodule.span (Y.w667821 b) (Set.range fun l => g l / Y.x b ^ d)) →
    ∀ᶠ t : ℕ in atTop, ∀ b, ∃ A : Fin s → MvPolynomial (Fin (Y.M + 1)) k, (∀ l, (A l).IsHomogeneous (e + t)) ∧
      Y.x b ^ t * w = ∑ l, aeval Y.x (A l) * g l

def w580946 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (C : Pair (M + 1) n)
    (ω : Fin C.P → Derivation k K K →ₗ[K] K) (ε : Fin C.P → K) : Prop := w911593 (k := k) x C.w715738 ∧
  ∃ (σ : Fin C.R → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (θ : Fin C.R → Fin C.P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin C.P → MvPolynomial (Fin (M + 1)) k), (∀ i l, C.field i l = map (algebraMap k ℂ) (σ i l)) ∧
    (∀ i a, C.value i a = map (algebraMap k ℂ) (θ i a)) ∧ (∀ a, C.euler a = map (algebraMap k ℂ) (u a) ∧ ε a = aeval x (u a)) ∧
      ∀ D : Derivation k K K, ∃ c : Fin C.R → K, (∀ l, ∑ i, c i * aeval x (σ i l) = D (x l)) ∧
        ∀ a, ∑ i, c i * aeval x (θ i a) = ω a D

def w137285 {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (D : Fin n → Derivation k K K) :
    Fin (n + 1) → Fin P → K := Fin.cons ε fun j a => ω a (D j)

def w446186 (Y₀ Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n r : ℕ) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) : Prop :=
  (∀ D : Fin n → Derivation k K K, LinearIndependent K D → ∃ α, v015178 (w137285 ω ε D) α ≠ 0) ∧
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∀ b, (∀ i, Y.x i / Y.x b ∈ O) → ∃ z : Fin n → K,
    (∀ i, z i ≠ 0 ∧ (w193029 g d Y₀.x O → O.valuation (z i) = 1)) ∧ ∀ α, ∃ c ∈ O, ∀ D : Fin n → Derivation k K K,
      v015178 (w137285 ω ε D) α = c * Y.x b ^ r * w733592.v882934 D z

def w366827 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y₀ Y : v827334 k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), w502629 k K n → (∀ l, (g l).IsHomogeneous d) → w096905 Y₀ Y g d n →
  ∃ (C : Pair (Y.M + 1) n) (ω : _) (ε : _), w580946 Y.x C ω ε ∧ w446186 Y₀ Y g d n ((n + 1) * (C.k + 1)) ω ε ∧
    ∀ y ∈ C.v668078, ∃ (a : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ) (c : K),
      (∀ i, (a i).IsHomogeneous e ∧ aeval Y.x (a i) = c * Y₀.x i) ∧ (fun i => aeval y (a i)) ≠ 0 ∧
        ∃ l, aeval (fun i => aeval y (a i)) (g l) ≠ 0

def w919137 {P : ℕ} (x : Fin N → K) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (ξ : Fin n → K)
    (D : Fin n → Derivation k K K) (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin P) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, v137121 (fun a α => algebraMap k K (l i a α)) x (w137285 ω ε D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, w685947 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * v015178 (w137285 ω ε D) α)

def w915567 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ Y : v827334 k K)
  (n s d r P : ℕ) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K),
  w502629 k K n → w446186 Y₀ Y g d n r ω ε → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
    w919137 Y.x ω ε ξ D l ζ ∧ ∀ (m j : ℕ) (w : K), j < m → w ≠ 0 → w884518 k Y.x ξ ((r + 1) * m) j w →
      w015583 g d Y₀.x n

def w280005 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Pair (M + 1) n} {Z : v748001 n} (u : w045503 C Z) : Prop := w744866 ξ t Δ Z ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num i = w379750 S ∧ w492717 ξ t S = aeval ξ Δ * x i

def w791061 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), w580946 Y.x C ω ε → w919137 Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) (u : w045503 C Z), w280005 Y.x ξ t Δ u ∧
      ∀ p ∈ Z.w715738, aeval (Z.v455516 u.num 1 p) h ≠ 0

def w026460 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K)
  (C : Pair (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) (u : w045503 C Z)
  (m j : ℕ) (w : K) (δ : ℝ), w911593 (k := k) Y.x C.w715738 → w280005 Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    w ≠ 0 → w884518 k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.w715738, eval p.1 h ≠ 0 → C.v741303 δ (Z.v455516 u.num 1 p)

def v633830 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Pair (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) (u : w045503 C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), w280005 x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.w715738,
    ‖w021680 (S i) p‖ ^ 2 * w142498 (Z.v455516 u.num 1 p) ^ E ≤ B * (1 + w142498 p.1) ^ j) →
  ∃ w : Fin r → K, LinearIndependent k w ∧ ∀ a, w884518 k x ξ E j (w a)

def w463235 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → w580946 Y.x C ω ε → w919137 Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    (∀ y ∈ C.v668078, aeval y h ≠ 0 → ∃ B, ∀ᶠ x in nhds y, C.w292626 x B) →
      ∃ (m j : ℕ) (w : K), j < m ∧ w ≠ 0 ∧ w884518 k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w

end w439130.w772194.v795747
