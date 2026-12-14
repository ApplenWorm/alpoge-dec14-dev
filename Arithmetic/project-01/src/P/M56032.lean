import P.M18323
import P.M17540
import R.M27649

noncomputable section

open MvPolynomial w439130.V.w052580 Filter CategoryTheory AlgebraicGeometry

namespace w439130.w772194

def w536342 : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def w197764 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : w475708 k) (n : ℕ), 0 < n →
  w502629 k V.v777681 n → w450912 {y : v506607 (V.M + 1) | V.w884527 y} →
    w612203 k V.v777681 n

def w091438 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : w475708 k) (n e : ℕ)
  (G : MvPolynomial (Fin (V.M + 1)) k), 0 < n → w502629 k V.v777681 n → G.IsHomogeneous e → G ∉ V.ideal →
    w910908 {y : v506607 (V.M + 1) | V.w884527 y} {y | aeval y G = 0} →
      w612203 k V.v777681 n

def v442897 : Prop := ∀ (F : Type) [Field F] (M : ℕ) (P : Set (Projectivization F (Fin (M + 1) → F))), P.Infinite →
  ∃ (V : w475708 F) (h : V.M = M) (n : ℕ) (Q : Set (Projectivization F (Fin (M + 1) → F))), 0 < n ∧
    w502629 F V.v777681 n ∧ Q ⊆ P ∧ ∀ (g : MvPolynomial (Fin (M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ rename (Fin.cast (congrArg (· + 1) h.symm)) g ∈ V.ideal) ∧
        ({x ∈ Q | aeval x.rep g = 0}.Infinite → ∀ x ∈ Q, aeval x.rep g = 0) ∧ Q.Infinite

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def w200862 (Y : v827334 k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X),
    (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.w667821 b))) ∧
      Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η) ∧
    (∀ x : X, ∃ b q, (ι b).base q = x) ∧
    ∀ b c (q : PrimeSpectrum (Y.w667821 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b) ∉ q.asIdeal

def w432258 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : v827334 k K),
  ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)), w200862 Y f

def w372573 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : v827334 k K)
  (J : ∀ b, Ideal (Y.w667821 b)), (∀ b c (a : Y.w667821 b), a ∈ J b → ∃ (e : ℕ) (a' : Y.w667821 c), a' ∈ J c ∧
    (a' : K) = a * (Y.x b / Y.x c) ^ e) → ∃ (R e : ℕ) (g : Fin R → K) (a : ∀ b, Fin R → Y.w667821 b),
      ∀ b, (∀ l, (a b l : K) = g l / Y.x b ^ e) ∧ J b = Ideal.span (Set.range (a b))

def w248443 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : v827334 k K) (X X' : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) (J : X.IdealSheafData), w200862 Y f → w947660.w718279 π J →
    Nonempty X' → ∃ Y' : v827334 k K, w200862 Y' (π ≫ f)

def w611878 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], Nonempty (v827334 k K) →
  ∃ Y : v827334 k K, ∀ b, Algebra.Smooth k (Y.w667821 b)

def w911593 [Algebra k ℂ] {N : ℕ} (x : Fin N → K) (S : Set (v506607 N)) : Prop := ∀ y, y ∈ S ↔ y ≠ 0 ∧
  ∀ (G : MvPolynomial (Fin N) k) (e : ℕ), G.IsHomogeneous e → aeval x G = 0 → aeval y G = 0

def w095043 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K),
  w502629 k K n → (∀ b, Algebra.Smooth k (Y.w667821 b)) → ∃ C : Cone (Y.M + 1) n, w911593 (k := k) Y.x C.w715738

def v405209 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : w475708 k) (Y : v827334 k V.v777681)
  (S : Set (v506607 (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), w911593 (k := k) Y.x S →
  G.IsHomogeneous g → G ∉ V.ideal → w161815 {y : v506607 (V.M + 1) | V.w884527 y} ∧
  ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
      aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
      (fun i => aeval y (a i)) ∈ insert 0 {y : v506607 (V.M + 1) | V.w884527 y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l

variable (k) in
def w685947 {κ : Type} (g : κ → K) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)

variable (k) in
def w884518 {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (E j : ℕ) (s : K) : Prop :=
  ∀ b, w685947 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) (s * x b ^ E)

def w540563 {N : ℕ} (x : Fin N → K) (D : Fin n → Derivation k K K) : Fin (n + 1) → Fin N → K :=
  Fin.cons x fun j i => D j (x i)

def w919137 {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin N) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, v137121 (fun a α => algebraMap k K (l i a α)) x (w540563 x D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, w685947 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * v015178 (w540563 x D) α)

def w365929 : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ι] (n : ℕ)
  (z : ι → K) (a : ι), w502629 k K n → z a ≠ 0 → IntermediateField.adjoin k (Set.range fun i => z i / z a) = ⊤ →
  ∃ ζ : Fin (n + 1) → K, (∀ i, ζ i ∈ Submodule.span k (Set.range z)) ∧ ζ 0 ≠ 0 ∧
    IsTranscendenceBasis k (fun i : Fin n => ζ i.succ / ζ 0) ∧ ∀ i, w685947 k ζ (z i)

def w634484 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K),
  w502629 k K n → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), w919137 Y.x ξ D l ζ

def w127009 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ)
  (Y : v827334 k K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), w919137 Y.x ξ D l ζ →
    ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → w884518 k Y.x ξ ((n + 2) * m) j s → w612203 k K n

def w230924 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K)
  (ξ : Fin n → K), 0 < n → IsTranscendenceBasis k ξ → (∀ E, ∃ j s, s ≠ 0 ∧ w884518 k Y.x ξ E j s) ∧
    ∃ C : ℕ, ∀ (E j i r : ℕ) (s : Fin r → K), (∀ t, w884518 k Y.x ξ E j t → t = 0) → LinearIndependent k s →
      (∀ a, w884518 k Y.x ξ E (j + i) (s a)) → r ≤ C * i * (j + i + 1) ^ (n - 1)

def w492717 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) : K :=
  S.eval₂ (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

def w852888 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n j : ℕ) (ξ : Fin n → K) (w : K),
  AlgebraicIndependent k ξ → (w685947 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w ↔
    ∃ Q : Polynomial (MvPolynomial (Fin n) k), Q.Monic ∧ Irreducible Q ∧ w492717 ξ w Q = 0 ∧
      ∀ r, (Q.coeff r).totalDegree ≤ j * (Q.natDegree - r))

def w379750 [Algebra k ℂ] (S : Polynomial (MvPolynomial (Fin n) k)) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  S.map (MvPolynomial.map (algebraMap k ℂ))

def w744866 [Algebra k ℂ] (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) : Prop :=
  Z.w739387 = map (algebraMap k ℂ) Δ ∧ (∃ P : Polynomial (MvPolynomial (Fin n) k), Z.eqn = w379750 P ∧
    (∃ a b, a * P + b * P.derivative = Polynomial.C Δ) ∧ ∀ S, w492717 ξ t S = 0 ↔ P ∣ S) ∧
      ∀ s : K, ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k), h ≠ 0 ∧
        s * aeval ξ h = w492717 ξ t S

def w041309 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (u : ι → K), Nonempty (v827334 k K) → IsTranscendenceBasis k ξ →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n), w744866 ξ t Δ Z ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), w492717 ξ t S = aeval ξ Δ * u i

def w817885 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K)
  (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) (D : Derivation k K K) (j : Fin n) (s : K)
  (S S' : Polynomial (MvPolynomial (Fin n) k)), w744866 ξ t Δ Z → (∀ i, D (ξ i) = if i = j then 1 else 0) →
    w492717 ξ t S = aeval ξ Δ * s → w492717 ξ t S' = aeval ξ Δ * D s → ∀ U τ, Z.w166675 U τ → ∀ y ∈ U,
      fderiv ℂ (fun z => w021680 (w379750 S) (z, τ z) / eval z Z.w739387) y (w984732 j) =
        w021680 (w379750 S') (y, τ y) / eval y Z.w739387

def w878916 : Prop := ∀ (k K κ : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ] (n : ℕ)
  (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) (F : Polynomial (MvPolynomial (Fin n) k))
  (G : κ → Polynomial (MvPolynomial (Fin n) k)), w744866 ξ t Δ Z →
    w685947 k (fun j => w492717 ξ t (G j)) (w492717 ξ t F) →
      ∃ B : ℝ, ∀ p ∈ Z.w715738, ‖w021680 (w379750 F) p‖ ^ 2 ≤ B * w142498 fun j => w021680 (w379750 (G j)) p

def w030284 : Prop := ∀ (k A ι : Type) [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι] (h : A) (a : ι → A) (z : A →ₐ[k] ℂ), h ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε

def w956144 : Prop := ∀ (k K κ ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ]
  [Nonempty κ] [Fintype ι] (n : ℕ) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) (c : ι → ℂ)
  (F : ι → Polynomial (MvPolynomial (Fin n) k)) (G : κ → Polynomial (MvPolynomial (Fin n) k)) (B : ℝ),
  w744866 ξ t Δ Z → LinearIndependent k c → (∀ p ∈ Z.w715738, ‖∑ a, c a * w021680 (w379750 (F a)) p‖ ^ 2 ≤
    B * w142498 fun j => w021680 (w379750 (G j)) p) → ∀ a, w685947 k (fun j => w492717 ξ t (G j)) (w492717 ξ t (F a))

def w280005 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Cone (M + 1) n} {Z : v748001 n} (u : w045503 C Z) : Prop := w744866 ξ t Δ Z ∧ u.e = 1 ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num 0 i = w379750 S ∧ w492717 ξ t S = aeval ξ Δ * x i

def w791061 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), w911593 (k := k) Y.x C.w715738 → w919137 Y.x ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) (u : w045503 C Z), w280005 Y.x ξ t Δ u ∧
      ∀ p ∈ Z.w715738, aeval (u.v779970 p) h ≠ 0

def w026460 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) (u : w045503 C Z)
  (m j : ℕ) (s : K) (δ : ℝ), w911593 (k := k) Y.x C.w715738 → w280005 Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    s ≠ 0 → w884518 k Y.x ξ ((n + 2) * m) j s →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.w715738, eval p.1 h ≠ 0 → C.v741303 δ (u.v779970 p)

def v633830 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Cone (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : v748001 n) (u : w045503 C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), w280005 x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.w715738,
    ‖w021680 (S i) p‖ ^ 2 * w142498 (u.v779970 p) ^ E ≤ B * (1 + w142498 p.1) ^ j) →
  ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, w884518 k x ξ E j (s a)

def w644955 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : v827334 k K)
  (C : Cone (Y.M + 1) n) (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → w502629 k K n → w911593 (k := k) Y.x C.w715738 →
    aeval Y.x h ≠ 0 → (∀ y ∈ C.w715738, aeval y h ≠ 0 → ∃ D, ∀ᶠ x in nhds y, C.w292626 x D) →
      w612203 k K n

end w439130.w772194
