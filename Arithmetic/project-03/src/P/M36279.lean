import P.M47479
import P.M17601

noncomputable section
namespace w439130.w611278.w561494
open CategoryTheory AlgebraicGeometry NumberField w681870 Dual w217432 v790910 w123946 MvPolynomial w595962

def w115927 {O ι R : Type} [CommRing O] [CommRing R] {I : Ideal (MvPolynomial ι O)} (M : w405970 I)
    (Q : Spec (.of R) ⟶ M.space.left) (e : O →+* R) (y : ι → R) : Prop := ∃ (k : ι) (u : Rˣ) (α : M.ring k →+* R),
  Q = Spec.map (CommRingCat.ofHom α) ≫ M.w667821 k ∧ (∀ o, α (M.w754557 k (C o)) = e o) ∧ ∀ i, y i = u * α (M.w754557 k (X i))

def w482450 {O : Type} [CommRing O] (a : O) : WeierstrassCurve.Projective O := ⟨a, 0, 1, 0, 0⟩

def w898502 : Prop := ∀ (K : w870640) [NumberField K] (W : WeierstrassCurve.Projective K) [W.IsElliptic],
  ∃ (A : w589644 K) (c : v209447 A.X (Fin 3)) (θ : v790910.w207321 A ≃+ (W.baseChange w340002).toProjective.Point), v790910.dim A = 1 ∧
    w718939 A c W.polynomial ∧ ∀ P, ∃ y, c.w588642 P.v207258 y ∧ (θ P).point = ⟦y⟧

def w425612 : Prop := ∀ (K : w870640) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : w589644 K)
  (c : v209447 A.X (Fin 3)), IsUnit W.Δ → w718939 A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    ∃ (M : w405970 (Ideal.span {W.polynomial})) (j : A.X.left ⟶ M.space.left), Smooth M.space.hom ∧
      IsReduced M.space.left ∧ IsPullback j A.X.hom M.space.hom (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) ∧
      ∀ (R : Type) [CommRing R] (e : K →+* R) (P : w300491 A e) y, c.w588642 P.v207258 y →
        w115927 M (P.v207258 ≫ j) (e.comp (algebraMap (𝓞 K) K)) y

def w668460 : Prop := ∀ (O : Type) [CommRing O] (a : O) (n : ℕ), 0 < n → ∃ (N : ℕ) (d : Fin N → ℕ)
  (p : Fin N → Fin 3 → MvPolynomial (Fin 3) O), (∀ α i, (p α i).IsHomogeneous (d α)) ∧
    ∀ (F : Type) [Field F] (e : O →+* F) (P : (w482450 (e a)).Point) (y z : Fin 3 → F), P.point = ⟦y⟧ →
      (n • P).point = ⟦z⟧ → (∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0

def w272833 : Prop := w668460 → ∀ (F : Type) [Field F] (a : F) (n : ℕ), a ^ 3 = 28 → 0 < n →
  {P : (w482450 a).Point | n • P = 0}.Finite

def w911207 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : w405970 (Ideal.span {f})),
  f.IsHomogeneous d₀ → (∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, w115927 M Q e y) ∧
    ∀ e y, w115927 M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', w115927 M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)) ∧
  ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O), IsReduced M.space.left →
    (∀ α i, (p α i).IsHomogeneous (d α)) → (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, w115927 M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → w115927 M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

def w197685 {K : Type} [Field K] (A : w864268 K) : Prop :=
  ∃ 𝒩 : w611878 A (𝓞 K), w481522 𝒩

def w140233 : Prop := w898502 → w425612 → w668460 → w272833 → w911207 →
  ∃ (K : w870640) (_ : NumberField K) (A : w864268 K), A.dim = 1 ∧ w197685 A

def w309230 : Prop :=
  (∃ (K : w870640) (_ : NumberField K) (A : w864268 K), A.dim = 1 ∧ w197685 A) → w312432

end w439130.w611278.w561494
